package tlc2.tool;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;

import tla2sany.semantic.ASTConstants;
import tla2sany.semantic.ExprNode;
import tla2sany.semantic.FormalParamNode;
import tla2sany.semantic.LetInNode;
import tla2sany.semantic.OpApplNode;
import tla2sany.semantic.OpDefNode;
import tla2sany.semantic.SymbolNode;
import tlc2.output.EC;
import tlc2.output.MP;
import tlc2.output.StatePrinter;
import tlc2.util.Context;
import tlc2.value.IBoolValue;
import tlc2.value.IValue;
import tlc2.value.impl.Enumerable;
import tlc2.value.impl.LazyValue;
import tlc2.value.impl.SetEnumValue;
import tlc2.value.impl.Value;
import tlc2.value.impl.ValueVec;
import util.Assert;
import util.Assert.TLCRuntimeException;

/**
 * Checks properties \EE x : F and \AA x : (A => B) of a finite-state model.
 * <p>
 * The hidden variables x = <<x1, ..., xn>> range over a finite set of
 * candidate tuples: the product of the sets Si of conjuncts xi \in Si of the
 * initial predicate, or, for \EE, the values that the formulas xi = e,
 * xi' = e and xi' \in S of the body produce on the state graph. F, A and B
 * are conjunctions of state predicates (initial), [][S]_v and []P (safety),
 * and WF_v(C), SF_v(C), []<>X and <>[]X (liveness). Fairness of the
 * specification must be a conjunction of WF and SF.
 * <p>
 * \EE: a behavior of the spec violates \EE x : F iff no sequence of hidden
 * values, possibly with additional steps that change only x (\EE ignores
 * stuttering), satisfies F. Hidden values form a finite automaton over the
 * spec's steps. For a finite prefix u, W(u) is the set of hidden values a run
 * can end in (subset construction); W(u) empty is a safety violation. For a
 * lasso u c^w, a run is accepting iff it satisfies F's liveness. The profile
 * of c maps each pair (v, v') of hidden values to the sets of liveness events
 * that runs over c from v to v' see. Profiles compose, there are finitely many,
 * and W(u) together with the profile of c decides whether u c^w has an
 * accepting run (Ramsey-based complementation). The checker enumerates
 * <<state, W>> pairs and, from every state, the <<state, profile, spec
 * fairness>> triples of closed walks; a fair cycle without an accepting run
 * is a counterexample.
 * <p>
 * \AA: x : (A => B) is violated iff some behavior of the spec and some hidden
 * values satisfy A but not B. The checker searches the product of the state
 * graph with the hidden values for a path violating B's safety, or for a fair
 * strongly connected component that satisfies A's liveness and violates a
 * conjunct of B's liveness (Streett emptiness), and extends the former by a
 * cycle satisfying A's liveness.
 * <p>
 * During evaluation, each xi is bound to a {@link Binding}, which
 * {@link tlc2.tool.impl.Spec#lookup} resolves to the value of xi in the state
 * being read.
 */
public final class TemporalQuantifierChecker {

	/** The value of a hidden variable in the state being read. */
	public static final class Binding {
		private Value cur;
		private Value next;
		private TLCState curState;
		private TLCState nextState;
		private boolean enabled;

		public Value in(final TLCState s) {
			if (s != null && s == this.curState) {
				return this.cur;
			}
			if (s != null && s == this.nextState) {
				return this.next;
			}
			// ENABLED evaluates primed expressions in partial successor states.
			return this.enabled ? this.next : this.cur;
		}
	}

	private static final int WF = 0, SF = 1, AE = 2, EA = 3;

	private static final class Formula {
		final ExprNode expr;
		final Context con;

		Formula(final ExprNode expr, final Context con) {
			this.expr = expr;
			this.con = con;
		}
	}

	/** WF_sub(act), SF_sub(act), []<>act or <>[]act. */
	private static final class Cond {
		final int kind;
		final ExprNode act;
		final ExprNode sub;
		final Context con;

		Cond(final int kind, final ExprNode act, final ExprNode sub, final Context con) {
			this.kind = kind;
			this.act = act;
			this.sub = sub;
			this.con = con;
		}
	}

	/** A conjunction of initial predicates, [][S]_v, []P and liveness. */
	private static final class Part {
		final List<Formula> inits = new ArrayList<>();
		final List<Formula> steps = new ArrayList<>();
		final List<Formula> always = new ArrayList<>();
		final List<Cond> live = new ArrayList<>();
	}

	private final ITool tool;
	private final String name;
	private final boolean exists;
	private final OpApplNode quant;
	private final List<Binding> bindings = new ArrayList<>();
	private final List<FormalParamNode> params = new ArrayList<>();
	private final List<Value[]> domains = new ArrayList<>();
	private final Part body = new Part(); // F for \EE, B for \AA
	private final Part assumption = new Part(); // A for \AA
	private final List<Formula> initAssigns = new ArrayList<>();
	private final List<Formula> stepAssigns = new ArrayList<>();
	private final List<int[]> assignTargets = new ArrayList<>();

	private TemporalQuantifierChecker(final ITool tool, final Action property) {
		this.tool = tool;
		this.name = property.getName().toString();
		this.quant = (OpApplNode) property.pred;
		this.exists = BuiltInOPs.getOpCode(this.quant.getOperator().getName()) == ToolGlobals.OPCODE_te;
		final Context c = bind(this.quant, property.con);
		final ExprNode f = (ExprNode) this.quant.getArgs()[0];
		if (this.exists) {
			split(f, c, this.body);
		} else {
			final OpApplNode imp = implication(f, c);
			if (imp == null) {
				fail("TLC checks \\AA x : F only if F is an implication A => B whose A has conjuncts x \\in S "
						+ "for finite sets S.");
			}
			split((ExprNode) imp.getArgs()[0], this.implCon, this.assumption);
			split((ExprNode) imp.getArgs()[1], this.implCon, this.body);
		}
		for (int i = 0; i < this.params.size(); i++) {
			if (this.domains.get(i) == null && !this.exists) {
				fail(String.format("TLC checks \\AA only if the antecedent of its body contains a conjunct %s "
						+ "\\in S for a finite set S.", this.params.get(i).getName()));
			}
		}
	}

	private Context implCon;

	/** Finds A => B in f, expanding operator definitions. */
	private OpApplNode implication(final ExprNode f, final Context c) {
		if (!(f instanceof OpApplNode)) {
			return null;
		}
		final OpApplNode appl = (OpApplNode) f;
		final SymbolNode op = appl.getOperator();
		final int opcode = BuiltInOPs.getOpCode(op.getName());
		if (opcode == ToolGlobals.OPCODE_implies) {
			this.implCon = c;
			return appl;
		}
		if (opcode == ToolGlobals.OPCODE_nop) {
			return implication((ExprNode) appl.getArgs()[0], c);
		}
		if (opcode == 0 && op.getKind() == ASTConstants.UserDefinedOpKind && ((OpDefNode) op).getBody() != null
				&& !((OpDefNode) op).getInRecursive()) {
			return implication(((OpDefNode) op).getBody(),
					this.tool.getOpContext((OpDefNode) op, appl.getArgs(), c, false));
		}
		return null;
	}

	private Context bind(final OpApplNode q, Context c) {
		for (final FormalParamNode x : q.getUnbdedQuantSymbols()) {
			final Binding b = new Binding();
			this.bindings.add(b);
			this.params.add(x);
			this.domains.add(null);
			c = c.cons(x, b);
		}
		return c;
	}

	private void fail(final String reason) {
		Assert.fail(EC.TLC_LIVE_CANNOT_HANDLE_FORMULA, this.quant + "\n" + reason);
	}

	private int level(final ExprNode e, final Context c) {
		return this.tool.getLevelBound(e, c, this.tool.getId());
	}

	private static int opcode(final ExprNode e) {
		return e instanceof OpApplNode ? BuiltInOPs.getOpCode(((OpApplNode) e).getOperator().getName()) : -1;
	}

	private static ExprNode arg(final ExprNode e, final int i) {
		return (ExprNode) ((OpApplNode) e).getArgs()[i];
	}

	private void split(final ExprNode expr, final Context c, final Part part) {
		if (expr instanceof OpApplNode) {
			final OpApplNode appl = (OpApplNode) expr;
			final SymbolNode op = appl.getOperator();
			final int opcode = opcode(expr);
			if (opcode == 0 && op.getKind() == ASTConstants.UserDefinedOpKind) {
				final OpDefNode odn = (OpDefNode) op;
				if (odn.getBody() != null && !odn.getInRecursive()
						&& (level(expr, c) > 1 || isSplittable(odn.getBody()))) {
					split(odn.getBody(), this.tool.getOpContext(odn, appl.getArgs(), c, false), part);
					return;
				}
			}
			switch (opcode) {
			case ToolGlobals.OPCODE_cl:
			case ToolGlobals.OPCODE_land:
				for (final Object a : appl.getArgs()) {
					split((ExprNode) a, c, part);
				}
				return;
			case ToolGlobals.OPCODE_nop:
				split(arg(expr, 0), c, part);
				return;
			case ToolGlobals.OPCODE_te:
			case ToolGlobals.OPCODE_tf:
				// Prenex form: \EE x : (P /\ \EE y : Q) equals \EE x, y : P /\ Q because y is
				// not free in P. Same for \AA in the consequent.
				if ((opcode == ToolGlobals.OPCODE_te) == this.exists) {
					split(arg(expr, 0), bind(appl, c), part);
					return;
				}
				fail("TLC does not check alternating \\EE and \\AA.");
				return;
			case ToolGlobals.OPCODE_box: {
				final ExprNode a = arg(expr, 0);
				if (opcode(a) == ToolGlobals.OPCODE_sa) {
					part.steps.add(new Formula(a, c));
					return;
				}
				if (opcode(a) == ToolGlobals.OPCODE_diamond && level(arg(a, 0), c) <= 2) {
					part.live.add(new Cond(AE, arg(a, 0), null, c));
					return;
				}
				if (level(a, c) <= 1) {
					part.always.add(new Formula(a, c));
					return;
				}
				break;
			}
			case ToolGlobals.OPCODE_diamond: {
				final ExprNode a = arg(expr, 0);
				if (opcode(a) == ToolGlobals.OPCODE_box && level(arg(a, 0), c) <= 2) {
					part.live.add(new Cond(EA, arg(a, 0), null, c));
					return;
				}
				break;
			}
			case ToolGlobals.OPCODE_wf:
			case ToolGlobals.OPCODE_sf:
				part.live.add(new Cond(opcode == ToolGlobals.OPCODE_wf ? WF : SF, arg(expr, 1), arg(expr, 0), c));
				return;
			case ToolGlobals.OPCODE_in: {
				final int i = boundIndex(arg(expr, 0), c);
				if (i >= 0 && this.domains.get(i) == null) {
					final Value set = (Value) this.tool.eval(arg(expr, 1), c, TLCState.Empty);
					if (set instanceof Enumerable && set.isFinite()) {
						this.domains.set(i, elements(set));
					}
				}
				break;
			}
			default:
				break;
			}
		}
		if (level(expr, c) > 1) {
			fail("TLC checks a body only if it is a conjunction of state predicates, [][A]_v, []P, WF, SF, "
					+ "[]<>P and <>[]P, but it contains:\n" + expr);
		}
		part.inits.add(new Formula(expr, c));
	}

	private static Value[] elements(final Value set) {
		final ValueVec vv = ((SetEnumValue) set.toSetEnum()).elems;
		final Value[] res = new Value[vv.size()];
		for (int j = 0; j < vv.size(); j++) {
			res[j] = vv.elementAt(j);
		}
		return res;
	}

	private static boolean isSplittable(final ExprNode body) {
		final int opcode = opcode(body);
		return opcode == ToolGlobals.OPCODE_cl || opcode == ToolGlobals.OPCODE_land || opcode == ToolGlobals.OPCODE_in;
	}

	/** @return i if expr denotes the i-th hidden variable, and -1 otherwise. */
	private int boundIndex(final ExprNode expr, final Context c) {
		if (!(expr instanceof OpApplNode) || ((OpApplNode) expr).getArgs().length != 0) {
			return -1;
		}
		final Object val = c.lookup(((OpApplNode) expr).getOperator());
		for (int i = 0; i < this.bindings.size(); i++) {
			if (val == this.bindings.get(i)) { // not equals: LazyValues refuse equality checks
				return i;
			}
		}
		if (val instanceof LazyValue && ((LazyValue) val).expr instanceof ExprNode) {
			return boundIndex((ExprNode) ((LazyValue) val).expr, ((LazyValue) val).con);
		}
		return -1;
	}

	// ---------------------------------------------------------------------
	// Domain inference (\EE only): x = e, x' = e and x' \in S in the body.

	private void collectAssigns(final ExprNode expr, final Context c, final boolean primed, final int depth) {
		if (depth > 64) {
			return;
		}
		if (expr instanceof LetInNode) {
			collectAssigns(((LetInNode) expr).getBody(), c, primed, depth + 1);
			return;
		}
		if (!(expr instanceof OpApplNode)) {
			return;
		}
		final OpApplNode appl = (OpApplNode) expr;
		final int opcode = opcode(expr);
		if (opcode == ToolGlobals.OPCODE_eq || opcode == ToolGlobals.OPCODE_in) {
			ExprNode lhs = arg(expr, 0);
			boolean isPrimed = false;
			if (opcode(lhs) == ToolGlobals.OPCODE_prime) {
				lhs = arg(lhs, 0);
				isPrimed = true;
			}
			final int i = boundIndex(lhs, c);
			if (i >= 0 && isPrimed == primed) {
				(primed ? this.stepAssigns : this.initAssigns).add(new Formula(expr, c));
				this.assignTargets.add(new int[] { primed ? 1 : 0, i });
			}
		}
		final SymbolNode op = appl.getOperator();
		if (opcode == 0 && op.getKind() == ASTConstants.UserDefinedOpKind && ((OpDefNode) op).getBody() != null
				&& !((OpDefNode) op).getInRecursive()) {
			collectAssigns(((OpDefNode) op).getBody(),
					this.tool.getOpContext((OpDefNode) op, appl.getArgs(), c, false), primed, depth + 1);
		}
		for (final Object a : appl.getArgs()) {
			if (a instanceof ExprNode) {
				collectAssigns((ExprNode) a, c, primed, depth + 1);
			}
		}
	}

	private int targetOf(final Formula f) {
		final ExprNode lhs = opcode(arg(f.expr, 0)) == ToolGlobals.OPCODE_prime ? arg(arg(f.expr, 0), 0)
				: arg(f.expr, 0);
		return boundIndex(lhs, f.con);
	}

	private static final int MAX_INFERRED = 1_000;

	/** Infers the domains of hidden variables without xi \in S on the state graph. */
	private void inferDomains(final Graph g) {
		final int n = this.params.size();
		final List<Set<Value>> vals = new ArrayList<>();
		boolean needed = false;
		for (int i = 0; i < n; i++) {
			if (this.domains.get(i) == null) {
				needed = true;
				vals.add(new LinkedHashSet<>());
			} else {
				vals.add(new LinkedHashSet<>(Arrays.asList(this.domains.get(i))));
			}
		}
		if (!needed) {
			return;
		}
		for (final Formula f : this.body.inits) {
			collectAssigns(f.expr, f.con, false, 0);
		}
		for (final Formula f : this.body.steps) {
			collectAssigns(f.expr, f.con, true, 0);
		}
		for (int i = 0; i < n; i++) {
			if (this.domains.get(i) == null && !hasAssign(i)) {
				fail(String.format("TLC cannot determine the values of %s: its initial predicate has no conjunct "
						+ "%s \\in S or %s = e, or its actions no %s' = e or %s' \\in S.", this.params.get(i).getName(),
						this.params.get(i).getName(), this.params.get(i).getName(), this.params.get(i).getName(),
						this.params.get(i).getName()));
			}
		}
		{
			for (final long s0 : g.inits) {
				for (final Value[] t : product(bootstrap(vals))) {
					bindState(t, g.states.get(s0));
					for (final Formula f : this.initAssigns) {
						addValues(vals, f, g.states.get(s0), TLCState.Empty);
					}
				}
			}
			// Evaluate each tuple of values once, until no new value appears.
			final Set<List<Value>> done = new HashSet<>();
			boolean changed = true;
			while (changed) {
				changed = false;
				final List<Value[]> todo = new ArrayList<>();
				for (final Value[] t : product(bootstrap(vals))) {
					if (done.add(Arrays.asList(t))) {
						todo.add(t);
					}
				}
				for (final Map.Entry<Long, List<Edge>> e : g.succ.entrySet()) {
					final TLCState s = g.states.get(e.getKey());
					for (final Edge edge : e.getValue()) {
						final TLCState s1 = edge.to == e.getKey() ? s.copy() : g.states.get(edge.to);
						for (final Value[] t : todo) {
							bindState(t, s);
							for (final Formula f : this.stepAssigns) {
								changed |= addValues(vals, f, s, s1);
							}
						}
					}
				}
			}
		}
		for (int i = 0; i < n; i++) {
			if (this.domains.get(i) == null && vals.get(i).isEmpty()) {
				fail(String.format("TLC cannot determine the values of %s; add a conjunct %s \\in S to the "
						+ "initial predicate.", this.params.get(i).getName(), this.params.get(i).getName()));
			}
			if (this.domains.get(i) == null) {
				this.domains.set(i, vals.get(i).toArray(new Value[0]));
			}
		}
	}

	private boolean hasAssign(final int i) {
		for (final Formula f : this.initAssigns) {
			if (targetOf(f) == i) {
				return true;
			}
		}
		for (final Formula f : this.stepAssigns) {
			if (targetOf(f) == i) {
				return true;
			}
		}
		return false;
	}

	private boolean addValues(final List<Set<Value>> vals, final Formula f, final TLCState s, final TLCState s1) {
		final int i = targetOf(f);
		if (this.domains.get(i) != null) {
			return false;
		}
		final Value rhs;
		try {
			rhs = (Value) this.tool.eval(arg(f.expr, 1), f.con, s, s1, EvalControl.Clear);
		} catch (TLCRuntimeException | EvalException | NullPointerException e) {
			// E.g. x' = Head(q) where the action requires q # <<>>. A missing candidate can
			// only make TLC report a violation of \EE, never miss one.
			return false;
		}
		boolean changed = false;
		if (opcode(f.expr) == ToolGlobals.OPCODE_eq) {
			changed = vals.get(i).add(rhs);
		} else if (rhs instanceof Enumerable && rhs.isFinite()) {
			for (final Value v : elements(rhs)) {
				changed |= vals.get(i).add(v);
			}
		}
		if (vals.get(i).size() > MAX_INFERRED) {
			fail(String.format("%s takes more than %d values; add a conjunct %s \\in S for a finite set S.",
					this.params.get(i).getName(), MAX_INFERRED, this.params.get(i).getName()));
		}
		return changed;
	}

	/** Unknown domains become {null}, so that the other variables can be enumerated. */
	private static List<List<Value>> bootstrap(final List<Set<Value>> vals) {
		final List<List<Value>> res = new ArrayList<>();
		for (final Set<Value> v : vals) {
			res.add(v.isEmpty() ? Collections.singletonList((Value) null) : new ArrayList<>(v));
		}
		return res;
	}

	private static List<Value[]> product(final List<? extends Iterable<Value>> sets) {
		List<Value[]> res = new ArrayList<>();
		res.add(new Value[sets.size()]);
		for (int i = 0; i < sets.size(); i++) {
			final List<Value[]> next = new ArrayList<>();
			for (final Value[] t : res) {
				for (final Value v : sets.get(i)) {
					final Value[] t1 = t.clone();
					t1[i] = v;
					next.add(t1);
				}
			}
			res = next;
		}
		return res;
	}

	// ---------------------------------------------------------------------
	// Evaluation.

	private Value[][] cands; // candidate tuples

	private void bindState(final Value[] t, final TLCState s) {
		for (int i = 0; i < this.bindings.size(); i++) {
			final Binding b = this.bindings.get(i);
			b.cur = t[i];
			b.next = null;
			b.curState = s;
			b.nextState = null;
			b.enabled = false;
		}
	}

	private void bindStep(final Value[] t, final TLCState s, final Value[] t1, final TLCState s1) {
		for (int i = 0; i < this.bindings.size(); i++) {
			final Binding b = this.bindings.get(i);
			b.cur = t[i];
			b.next = t1[i];
			b.curState = s;
			b.nextState = s1;
			b.enabled = false;
		}
	}

	private boolean isTrue(final ExprNode e, final Context c, final TLCState s0, final TLCState s1) {
		final IValue val = this.tool.eval(e, c, s0, s1, EvalControl.Clear);
		if (!(val instanceof IBoolValue)) {
			Assert.fail(EC.TLC_EXPECTED_VALUE, new String[] { "boolean", e.toString() });
		}
		return ((IBoolValue) val).getVal();
	}

	private boolean initHolds(final Part p, final TLCState s, final int t) {
		bindState(this.cands[t], s);
		for (final Formula f : p.inits) {
			if (!isTrue(f.expr, f.con, s, TLCState.Empty)) {
				return false;
			}
		}
		return alwaysHolds(p, s, t);
	}

	private boolean alwaysHolds(final Part p, final TLCState s, final int t) {
		bindState(this.cands[t], s);
		for (final Formula f : p.always) {
			if (!isTrue(f.expr, f.con, s, TLCState.Empty)) {
				return false;
			}
		}
		return true;
	}

	/** s1 must be a distinct object from s, also for stuttering steps. */
	private boolean stepHolds(final Part p, final TLCState s, final int t, final TLCState s1, final int t1) {
		if (!alwaysHolds(p, s1, t1)) {
			return false;
		}
		bindStep(this.cands[t], s, this.cands[t1], s1);
		for (final Formula f : p.steps) {
			if (!isTrue(f.expr, f.con, s, s1)) {
				return false;
			}
		}
		return true;
	}

	/** <<act>>_sub on the step (or act alone if sub is null). */
	private boolean angle(final ExprNode act, final ExprNode sub, final Context c, final TLCState s,
			final TLCState s1) {
		if (sub != null) {
			final IValue v0 = this.tool.eval(sub, c, s, TLCState.Empty, EvalControl.Clear);
			final IValue v1 = this.tool.eval(sub, c, s1, TLCState.Empty, EvalControl.Clear);
			if (v0.equals(v1)) {
				return false;
			}
		}
		return isTrue(act, c, s, s1);
	}

	private final Map<Long, Boolean> enabledCache = new HashMap<>();

	/** ENABLED <<act>>_sub at (s, t), with the hidden variables' next values ranging over the candidates. */
	private boolean witnessEnabled(final int condIdx, final Cond cond, final TLCState s, final int t) {
		final long key = ((s.fingerPrint() * 31 + t) * 131 + condIdx);
		final Boolean cached = this.enabledCache.get(key);
		if (cached != null) {
			return cached;
		}
		boolean res = false;
		for (int t1 = 0; t1 < this.cands.length && !res; t1++) {
			for (int i = 0; i < this.bindings.size(); i++) {
				final Binding b = this.bindings.get(i);
				b.cur = this.cands[t][i];
				b.next = this.cands[t1][i];
				b.curState = s;
				b.nextState = null;
				b.enabled = true;
			}
			res = this.tool.enabled(cond.act, Context.branch(cond.con), s, TLCStateFun.Empty, cond.sub,
					IActionItemList.CHANGED) != null;
		}
		this.enabledCache.put(key, res);
		return res;
	}

	/**
	 * Events of the liveness conditions on the step (s, t) -> (s1, t1): bit 2j is
	 * the "good" event of condition j (WF: ~ENABLED or <<C>>_v, SF: <<C>>_v,
	 * []<>X: X), bit 2j+1 the "bad" one (SF: ENABLED, <>[]X: ~X).
	 */
	private long events(final List<Cond> conds, final int offset, final TLCState s, final int t, final TLCState s1,
			final int t1) {
		long f = 0;
		for (int j = 0; j < conds.size(); j++) {
			final Cond c = conds.get(j);
			final int bit = 2 * (offset + j);
			switch (c.kind) {
			case WF:
				if (!witnessEnabled(offset + j, c, s, t) || stepAngle(c, s, t, s1, t1)) {
					f |= 1L << bit;
				}
				break;
			case SF:
				if (stepAngle(c, s, t, s1, t1)) {
					f |= 1L << bit;
				}
				if (witnessEnabled(offset + j, c, s, t)) {
					f |= 1L << (bit + 1);
				}
				break;
			case AE:
				if (holdsX(c, s, t, s1, t1)) {
					f |= 1L << bit;
				}
				break;
			default: // EA
				if (!holdsX(c, s, t, s1, t1)) {
					f |= 1L << (bit + 1);
				}
				break;
			}
		}
		return f;
	}

	private boolean stepAngle(final Cond c, final TLCState s, final int t, final TLCState s1, final int t1) {
		bindStep(this.cands[t], s, this.cands[t1], s1);
		return angle(c.act, c.sub, c.con, s, s1);
	}

	private boolean holdsX(final Cond c, final TLCState s, final int t, final TLCState s1, final int t1) {
		if (level(c.act, c.con) <= 1) {
			bindState(this.cands[t], s);
			return isTrue(c.act, c.con, s, TLCState.Empty);
		}
		bindStep(this.cands[t], s, this.cands[t1], s1);
		return isTrue(c.act, c.con, s, s1);
	}

	/** @return true iff a run whose cycle sees the events f satisfies all conditions. */
	private static boolean accepts(final List<Cond> conds, final int offset, final long f) {
		for (int j = 0; j < conds.size(); j++) {
			final int bit = 2 * (offset + j);
			final boolean good = (f & (1L << bit)) != 0;
			final boolean bad = (f & (1L << (bit + 1))) != 0;
			switch (conds.get(j).kind) {
			case WF:
			case AE:
				if (!good) {
					return false;
				}
				break;
			case SF:
				if (!good && bad) {
					return false;
				}
				break;
			default: // EA
				if (bad) {
					return false;
				}
				break;
			}
		}
		return true;
	}

	// ---------------------------------------------------------------------
	// The state graph and the fairness of the specification.

	private static final class Edge {
		final long to;
		final Action action;

		Edge(final long to, final Action action) {
			this.to = to;
			this.action = action;
		}
	}

	private static final class Graph {
		final Map<Long, TLCState> states = new HashMap<>();
		final Map<Long, List<Edge>> succ = new HashMap<>();
		final List<Long> inits = new ArrayList<>();
	}

	private Graph buildGraph() {
		final Graph g = new Graph();
		final ArrayDeque<Long> queue = new ArrayDeque<>();
		final StateVec inits = this.tool.getInitStates();
		for (int i = 0; i < inits.size(); i++) {
			final TLCState s0 = inits.elementAt(i);
			if (this.tool.isInModel(s0) && g.states.putIfAbsent(s0.fingerPrint(), s0) == null) {
				g.inits.add(s0.fingerPrint());
				queue.add(s0.fingerPrint());
			}
		}
		final Action[] actions = this.tool.getActions();
		while (!queue.isEmpty()) {
			final long fp = queue.poll();
			final TLCState s = g.states.get(fp);
			final List<Edge> edges = new ArrayList<>();
			final Set<Long> seen = new HashSet<>();
			edges.add(new Edge(fp, null)); // stuttering
			seen.add(fp);
			for (final Action a : actions) {
				final StateVec nexts = this.tool.getNextStates(a, s);
				for (int i = 0; i < nexts.size(); i++) {
					final TLCState s1 = nexts.elementAt(i);
					if (!this.tool.isInModel(s1) || !this.tool.isInActions(s, s1)) {
						continue;
					}
					final long fp1 = s1.fingerPrint();
					if (seen.add(fp1)) {
						edges.add(new Edge(fp1, a));
					}
					if (g.states.putIfAbsent(fp1, s1) == null) {
						queue.add(fp1);
					}
				}
			}
			g.succ.put(fp, edges);
		}
		return g;
	}

	private final List<Cond> specFairness = new ArrayList<>();

	private void collectSpecFairness() {
		for (final Action a : this.tool.getTemporals()) {
			fairness((ExprNode) a.pred, a.con);
		}
	}

	private void fairness(final ExprNode expr, final Context c) {
		final int opcode = opcode(expr);
		if (opcode == ToolGlobals.OPCODE_wf || opcode == ToolGlobals.OPCODE_sf) {
			this.specFairness.add(new Cond(opcode == ToolGlobals.OPCODE_wf ? WF : SF, arg(expr, 1), arg(expr, 0), c));
			return;
		}
		if (opcode == ToolGlobals.OPCODE_cl || opcode == ToolGlobals.OPCODE_land) {
			for (final Object a : ((OpApplNode) expr).getArgs()) {
				fairness((ExprNode) a, c);
			}
			return;
		}
		if (opcode == ToolGlobals.OPCODE_nop) {
			fairness(arg(expr, 0), c);
			return;
		}
		if (opcode == ToolGlobals.OPCODE_bf) {
			final IContextEnumerator ctxs = this.tool.contexts((OpApplNode) expr, c, TLCState.Empty, TLCState.Empty,
					EvalControl.Clear);
			Context c1;
			while ((c1 = ctxs.nextElement()) != null) {
				fairness(arg(expr, 0), c1);
			}
			return;
		}
		if (opcode == 0 && expr instanceof OpApplNode) {
			final SymbolNode op = ((OpApplNode) expr).getOperator();
			if (op.getKind() == ASTConstants.UserDefinedOpKind && ((OpDefNode) op).getBody() != null) {
				fairness(((OpDefNode) op).getBody(),
						this.tool.getOpContext((OpDefNode) op, ((OpApplNode) expr).getArgs(), c, false));
				return;
			}
		}
		fail("TLC checks liveness under temporal quantifiers only if the fairness of the specification is a "
				+ "conjunction of WF and SF, but it contains:\n" + expr);
	}

	/** Bits 3i, 3i+1, 3i+2: the step is <<A_i>>_v, A_i is enabled, A_i is disabled. */
	private long specEvents(final TLCState s, final TLCState s1) {
		long f = 0;
		for (int i = 0; i < this.specFairness.size(); i++) {
			final Cond c = this.specFairness.get(i);
			if (angle(c.act, c.sub, c.con, s, s1)) {
				f |= 1L << (3 * i);
			}
			final boolean en = this.tool.enabled(c.act, Context.branch(c.con), s, TLCStateFun.Empty, c.sub,
					IActionItemList.CHANGED) != null;
			f |= 1L << (3 * i + (en ? 1 : 2));
		}
		return f;
	}

	private boolean specAccepts(final long f) {
		for (int i = 0; i < this.specFairness.size(); i++) {
			final boolean took = (f & (1L << (3 * i))) != 0;
			final boolean en = (f & (1L << (3 * i + 1))) != 0;
			final boolean dis = (f & (1L << (3 * i + 2))) != 0;
			if (this.specFairness.get(i).kind == WF ? !(took || dis) : !(took || !en)) {
				return false;
			}
		}
		return true;
	}

	// ---------------------------------------------------------------------
	// \EE: subset construction and profiles.

	/** Cells (v, v') of a letter or profile: the event sets of runs from v to v'. */
	private static final class Profile {
		final long[][] cells;
		private final int hash;

		Profile(final long[][] cells) {
			this.cells = cells;
			this.hash = Arrays.deepHashCode(cells);
		}

		@Override
		public boolean equals(final Object o) {
			return o instanceof Profile && ((Profile) o).hash == this.hash
					&& Arrays.deepEquals(((Profile) o).cells, this.cells);
		}

		@Override
		public int hashCode() {
			return this.hash;
		}
	}

	private static long[] toArray(final Set<Long> set) {
		if (set == null || set.isEmpty()) {
			return null;
		}
		final long[] res = new long[set.size()];
		int i = 0;
		for (final long l : set) {
			res[i++] = l;
		}
		Arrays.sort(res);
		return res;
	}

	private final Map<Long, Map<Long, Profile>> letters = new HashMap<>();

	/**
	 * The letter of the spec step s -> s1: hidden runs from v to v' that take
	 * steps changing only the hidden variables at s and then the step to s1.
	 */
	private Profile letter(final Graph g, final long s, final long s1) {
		final Map<Long, Profile> fromS = this.letters.computeIfAbsent(s, k -> new HashMap<>());
		Profile p = fromS.get(s1);
		if (p != null) {
			return p;
		}
		final int d = this.cands.length;
		final TLCState st = g.states.get(s);
		final TLCState copy = st.copy();
		final TLCState st1 = s == s1 ? copy : g.states.get(s1);
		final List<Cond> conds = this.body.live;
		final long[][] cells = new long[d * d][];
		for (int a = 0; a < d; a++) {
			// Steps at s that change only the hidden variables.
			final Map<Integer, Set<Long>> reach = new HashMap<>();
			final ArrayDeque<long[]> todo = new ArrayDeque<>();
			reach.computeIfAbsent(a, k -> new HashSet<>()).add(0L);
			todo.add(new long[] { a, 0L });
			while (!todo.isEmpty()) {
				final long[] n = todo.poll();
				final int b = (int) n[0];
				for (int b1 = 0; b1 < d; b1++) {
					if (stepHolds(this.body, st, b, copy, b1)) {
						final long f = n[1] | events(conds, 0, st, b, copy, b1);
						if (reach.computeIfAbsent(b1, k -> new HashSet<>()).add(f)) {
							todo.add(new long[] { b1, f });
						}
					}
				}
			}
			for (int c = 0; c < d; c++) {
				final Set<Long> cell = new HashSet<>();
				for (final Map.Entry<Integer, Set<Long>> e : reach.entrySet()) {
					final int b = e.getKey();
					if (stepHolds(this.body, st, b, st1, c)) {
						final long f = events(conds, 0, st, b, st1, c);
						for (final long f0 : e.getValue()) {
							cell.add(f0 | f);
						}
					}
				}
				cells[a * d + c] = toArray(cell);
			}
		}
		p = new Profile(cells);
		fromS.put(s1, p);
		return p;
	}

	private Profile compose(final Profile p, final Profile q) {
		final int d = this.cands.length;
		final long[][] cells = new long[d * d][];
		for (int a = 0; a < d; a++) {
			for (int c = 0; c < d; c++) {
				Set<Long> cell = null;
				for (int b = 0; b < d; b++) {
					final long[] x = p.cells[a * d + b];
					final long[] y = q.cells[b * d + c];
					if (x == null || y == null) {
						continue;
					}
					if (cell == null) {
						cell = new HashSet<>();
					}
					for (final long f : x) {
						for (final long g : y) {
							cell.add(f | g);
						}
					}
				}
				cells[a * d + c] = toArray(cell);
			}
		}
		return new Profile(cells);
	}

	private BitSet post(final BitSet w, final Profile p) {
		final int d = this.cands.length;
		final BitSet res = new BitSet(d);
		for (int a = w.nextSetBit(0); a >= 0; a = w.nextSetBit(a + 1)) {
			for (int c = 0; c < d; c++) {
				if (p.cells[a * d + c] != null) {
					res.set(c);
				}
			}
		}
		return res;
	}

	/** @return true iff some run from w accepts on the cycle whose profile is p, repeated forever. */
	private boolean cycleAccepts(final BitSet w, final Profile p) {
		final int d = this.cands.length;
		final BitSet reach = (BitSet) w.clone();
		BitSet frontier = (BitSet) w.clone();
		while (!frontier.isEmpty()) {
			final BitSet next = post(frontier, p);
			next.andNot(reach);
			reach.or(next);
			frontier = next;
		}
		for (int v = reach.nextSetBit(0); v >= 0; v = reach.nextSetBit(v + 1)) {
			final Set<Long> seen = new HashSet<>();
			final ArrayDeque<long[]> todo = new ArrayDeque<>();
			todo.add(new long[] { v, 0L });
			while (!todo.isEmpty()) {
				final long[] n = todo.poll();
				for (int u = 0; u < d; u++) {
					final long[] cell = p.cells[(int) n[0] * d + u];
					if (cell == null) {
						continue;
					}
					for (final long g : cell) {
						final long f = n[1] | g;
						if (u == v && accepts(this.body.live, 0, f)) {
							return true;
						}
						if (seen.add(((long) u << 48) ^ f)) {
							todo.add(new long[] { u, f });
						}
					}
				}
			}
		}
		return false;
	}

	private static final class PNode {
		final long state;
		final BitSet w;
		final PNode parent;
		final Action action;

		PNode(final long state, final BitSet w, final PNode parent, final Action action) {
			this.state = state;
			this.w = w;
			this.parent = parent;
			this.action = action;
		}
	}

	private static final class CNode {
		final long state;
		final Profile p;
		final long spec;
		final CNode parent;
		final Action action;

		CNode(final long state, final Profile p, final long spec, final CNode parent, final Action action) {
			this.state = state;
			this.p = p;
			this.spec = spec;
			this.parent = parent;
			this.action = action;
		}
	}

	private int checkExists(final Graph g) {
		final int d = this.cands.length;
		final Map<Long, List<PNode>> byState = new HashMap<>();
		final Set<String> seen = new HashSet<>();
		final ArrayDeque<PNode> queue = new ArrayDeque<>();
		for (final long s0 : g.inits) {
			final BitSet w = new BitSet(d);
			for (int t = 0; t < d; t++) {
				if (initHolds(this.body, g.states.get(s0), t)) {
					w.set(t);
				}
			}
			final PNode n = new PNode(s0, w, null, null);
			if (w.isEmpty()) {
				return printLasso(g, path(n), null, -1);
			}
			if (seen.add(s0 + ":" + w)) {
				queue.add(n);
				byState.computeIfAbsent(s0, k -> new ArrayList<>()).add(n);
			}
		}
		while (!queue.isEmpty()) {
			final PNode n = queue.poll();
			for (final Edge e : g.succ.get(n.state)) {
				final BitSet w1 = post(n.w, letter(g, n.state, e.to));
				final PNode n1 = new PNode(e.to, w1, n, e.action);
				if (w1.isEmpty()) {
					return printLasso(g, path(n1), null, -1);
				}
				if (seen.add(e.to + ":" + w1)) {
					queue.add(n1);
					byState.computeIfAbsent(e.to, k -> new ArrayList<>()).add(n1);
				}
			}
		}
		if (this.body.live.isEmpty()) {
			return EC.NO_ERROR;
		}
		// Liveness: closed walks from every state reached by the subset construction.
		for (final Map.Entry<Long, List<PNode>> entry : byState.entrySet()) {
			final long s = entry.getKey();
			final Set<CycleKey> visited = new HashSet<>();
			final ArrayDeque<CNode> cq = new ArrayDeque<>();
			for (final Edge e : g.succ.get(s)) {
				final CNode c = new CNode(e.to, letter(g, s, e.to),
						specEvents(g.states.get(s), e.to == s ? g.states.get(s).copy() : g.states.get(e.to)), null,
						e.action);
				if (visited.add(new CycleKey(c))) {
					cq.add(c);
				}
			}
			while (!cq.isEmpty()) {
				final CNode c = cq.poll();
				if (c.state == s && specAccepts(c.spec)) {
					for (final PNode pn : entry.getValue()) {
						if (!cycleAccepts(pn.w, c.p)) {
							final List<PNode> prefix = path(pn);
							return printLasso(g, prefix, cycle(c), prefix.size());
						}
					}
				}
				for (final Edge e : g.succ.get(c.state)) {
					final TLCState from = g.states.get(c.state);
					final CNode c1 = new CNode(e.to, compose(c.p, letter(g, c.state, e.to)),
							c.spec | specEvents(from, e.to == c.state ? from.copy() : g.states.get(e.to)), c,
							e.action);
					if (visited.add(new CycleKey(c1))) {
						cq.add(c1);
					}
				}
			}
		}
		return EC.NO_ERROR;
	}

	private static final class CycleKey {
		final long state;
		final Profile p;
		final long spec;

		CycleKey(final CNode c) {
			this.state = c.state;
			this.p = c.p;
			this.spec = c.spec;
		}

		@Override
		public boolean equals(final Object o) {
			if (!(o instanceof CycleKey)) {
				return false;
			}
			final CycleKey k = (CycleKey) o;
			return k.state == this.state && k.spec == this.spec && k.p.equals(this.p);
		}

		@Override
		public int hashCode() {
			return Long.hashCode(this.state) * 31 + Long.hashCode(this.spec) * 17 + this.p.hashCode();
		}
	}

	private static List<PNode> path(PNode n) {
		final List<PNode> res = new ArrayList<>();
		for (; n != null; n = n.parent) {
			res.add(0, n);
		}
		return res;
	}

	private static List<CNode> cycle(CNode n) {
		final List<CNode> res = new ArrayList<>();
		for (; n != null; n = n.parent) {
			res.add(0, n);
		}
		return res;
	}

	// ---------------------------------------------------------------------
	// \AA: search the product of the state graph and the hidden values.

	private static final class Prod {
		final long state;
		final int t;

		Prod(final long state, final int t) {
			this.state = state;
			this.t = t;
		}

		@Override
		public boolean equals(final Object o) {
			return o instanceof Prod && ((Prod) o).state == this.state && ((Prod) o).t == this.t;
		}

		@Override
		public int hashCode() {
			return Long.hashCode(this.state) * 31 + this.t;
		}
	}

	private static final class PEdge {
		final Prod from;
		final Prod to;
		final Action action;
		final boolean violatesB;
		final long events; // A's conditions, then B's
		final long spec;

		PEdge(final Prod from, final Prod to, final Action action, final boolean violatesB, final long events,
				final long spec) {
			this.from = from;
			this.to = to;
			this.action = action;
			this.violatesB = violatesB;
			this.events = events;
			this.spec = spec;
		}
	}

	private final Map<Prod, List<PEdge>> pSucc = new HashMap<>();
	private final Map<Prod, PEdge> pParent = new HashMap<>();
	private final List<Prod> pInits = new ArrayList<>();

	private int checkForAll(final Graph g) {
		final int d = this.cands.length;
		final ArrayDeque<Prod> queue = new ArrayDeque<>();
		final List<Prod> bad = new ArrayList<>();
		final List<Prod> badInits = new ArrayList<>();
		for (final long s0 : g.inits) {
			for (int t = 0; t < d; t++) {
				if (initHolds(this.assumption, g.states.get(s0), t)) {
					final Prod p = new Prod(s0, t);
					if (this.pParent.containsKey(p) || this.pInits.contains(p)) {
						continue;
					}
					this.pInits.add(p);
					queue.add(p);
					if (!initHolds(this.body, g.states.get(s0), t)) {
						badInits.add(p);
					}
				}
			}
		}
		final Set<Prod> seen = new HashSet<>(this.pInits);
		final int na = this.assumption.live.size();
		while (!queue.isEmpty()) {
			final Prod p = queue.poll();
			final TLCState s = g.states.get(p.state);
			final List<PEdge> out = new ArrayList<>();
			for (final Edge e : g.succ.get(p.state)) {
				final TLCState s1 = e.to == p.state ? s.copy() : g.states.get(e.to);
				final long spec = this.specFairness.isEmpty() ? 0 : specEvents(s, s1);
				for (int t1 = 0; t1 < d; t1++) {
					if (!stepHolds(this.assumption, s, p.t, s1, t1)) {
						continue;
					}
					final boolean violates = !stepHolds(this.body, s, p.t, s1, t1);
					final long ev = events(this.assumption.live, 0, s, p.t, s1, t1)
							| events(this.body.live, na, s, p.t, s1, t1);
					final Prod p1 = new Prod(e.to, t1);
					final PEdge pe = new PEdge(p, p1, e.action, violates, ev, spec);
					out.add(pe);
					if (seen.add(p1)) {
						this.pParent.put(p1, pe);
						queue.add(p1);
					}
					if (violates) {
						bad.add(p1);
						this.violationEdge.put(p1, pe);
					}
				}
			}
			this.pSucc.put(p, out);
		}
		// Safety violations of B that some fair behavior satisfying A extends.
		for (final Prod p : badInits) {
			final List<PEdge> lasso = fairLasso(Collections.singleton(p), -1);
			if (lasso != null) {
				return printProduct(g, p, null, lasso);
			}
		}
		for (final Prod p : bad) {
			final List<PEdge> lasso = fairLasso(Collections.singleton(p), -1);
			if (lasso != null) {
				return printProduct(g, null, this.violationEdge.get(p), lasso);
			}
		}
		// Liveness violations: a fair cycle satisfying A's liveness and violating one of B's conditions.
		for (int j = 0; j < this.body.live.size(); j++) {
			final List<PEdge> lasso = fairLasso(new HashSet<>(this.pInits), na + j);
			if (lasso != null) {
				return printProduct(g, null, null, lasso);
			}
		}
		return EC.NO_ERROR;
	}

	private final Map<Prod, PEdge> violationEdge = new HashMap<>();

	/**
	 * @param negated index of a condition of B that the cycle has to violate, or -1.
	 * @return a path from one of the starts followed by a cycle (as edges, the
	 *         cycle starting at the first edge whose from is the path's end) that
	 *         satisfies the spec's fairness and A's liveness, or null.
	 */
	private List<PEdge> fairLasso(final Set<Prod> starts, final int negated) {
		// Nodes reachable from the starts.
		final Set<Prod> reach = new HashSet<>(starts);
		final ArrayDeque<Prod> q = new ArrayDeque<>(starts);
		while (!q.isEmpty()) {
			for (final PEdge e : this.pSucc.getOrDefault(q.poll(), Collections.<PEdge>emptyList())) {
				if (reach.add(e.to)) {
					q.add(e.to);
				}
			}
		}
		final List<PEdge> edges = new ArrayList<>();
		for (final Prod p : reach) {
			for (final PEdge e : this.pSucc.getOrDefault(p, Collections.<PEdge>emptyList())) {
				if (allowed(e, negated)) {
					edges.add(e);
				}
			}
		}
		final List<PEdge> scc = findScc(edges, negated);
		if (scc == null) {
			return null;
		}
		return lasso(starts, scc, negated);
	}

	/** Co-Büchi restrictions: edges a cycle may use. */
	private boolean allowed(final PEdge e, final int negated) {
		final int na = this.assumption.live.size();
		for (int j = 0; j < na; j++) {
			if (this.assumption.live.get(j).kind == EA && (e.events & (1L << (2 * j + 1))) != 0) {
				return false;
			}
		}
		if (negated >= 0) {
			final int bit = 2 * negated;
			final boolean good = (e.events & (1L << bit)) != 0;
			switch (this.body.live.get(negated - na).kind) {
			case WF: // <>[](ENABLED /\ ~<<C>>_v)
			case AE: // <>[]~X
			case SF: // ... /\ <>[]~<<C>>_v
				return !good;
			default:
				return true;
			}
		}
		return true;
	}

	/** Büchi conditions: each mask must occur on some edge of the cycle (events or spec bits). */
	private List<long[]> buchi(final int negated) {
		final List<long[]> res = new ArrayList<>(); // {isSpec ? 1 : 0, mask}
		final int na = this.assumption.live.size();
		for (int j = 0; j < na; j++) {
			final int kind = this.assumption.live.get(j).kind;
			if (kind == WF || kind == AE) {
				res.add(new long[] { 0, 1L << (2 * j) });
			}
		}
		for (int i = 0; i < this.specFairness.size(); i++) {
			if (this.specFairness.get(i).kind == WF) {
				res.add(new long[] { 1, (1L << (3 * i)) | (1L << (3 * i + 2)) });
			}
		}
		if (negated >= 0) {
			final int kind = this.body.live.get(negated - na).kind;
			if (kind == SF) { // []<>ENABLED
				res.add(new long[] { 0, 1L << (2 * negated + 1) });
			} else if (kind == EA) { // []<>~X
				res.add(new long[] { 0, 1L << (2 * negated + 1) });
			}
		}
		return res;
	}

	/** Streett conditions {isSpec, took mask, enabled mask}: took infinitely often or enabled finitely often. */
	private List<long[]> streett() {
		final List<long[]> res = new ArrayList<>();
		for (int j = 0; j < this.assumption.live.size(); j++) {
			if (this.assumption.live.get(j).kind == SF) {
				res.add(new long[] { 0, 1L << (2 * j), 1L << (2 * j + 1) });
			}
		}
		for (int i = 0; i < this.specFairness.size(); i++) {
			if (this.specFairness.get(i).kind == SF) {
				res.add(new long[] { 1, 1L << (3 * i), 1L << (3 * i + 1) });
			}
		}
		return res;
	}

	private static boolean has(final PEdge e, final long[] cond, final int maskIdx) {
		return ((cond[0] == 1 ? e.spec : e.events) & cond[maskIdx]) != 0;
	}

	/** @return the edges of a strongly connected subgraph satisfying all conditions, or null. */
	private List<PEdge> findScc(final List<PEdge> edges, final int negated) {
		for (final List<PEdge> scc : sccs(edges)) {
			final List<PEdge> res = checkScc(scc, negated);
			if (res != null) {
				return res;
			}
		}
		return null;
	}

	private List<PEdge> checkScc(final List<PEdge> scc, final int negated) {
		for (final long[] b : buchi(negated)) {
			boolean found = false;
			for (final PEdge e : scc) {
				found |= has(e, b, 1);
			}
			if (!found) {
				return null;
			}
		}
		for (final long[] st : streett()) {
			boolean took = false, en = false;
			for (final PEdge e : scc) {
				took |= has(e, st, 1);
				en |= has(e, st, 2);
			}
			if (!took && en) {
				// Enabled infinitely often but never taken: drop the enabled states.
				final List<PEdge> rest = new ArrayList<>();
				for (final PEdge e : scc) {
					if (!has(e, st, 2)) {
						rest.add(e);
					}
				}
				return findScc(rest, negated);
			}
		}
		return scc;
	}

	/** Tarjan's algorithm; returns the edge sets of the nontrivial SCCs. */
	private static List<List<PEdge>> sccs(final List<PEdge> edges) {
		final Map<Prod, List<PEdge>> out = new HashMap<>();
		for (final PEdge e : edges) {
			out.computeIfAbsent(e.from, k -> new ArrayList<>()).add(e);
			out.computeIfAbsent(e.to, k -> new ArrayList<>());
		}
		final Map<Prod, Integer> index = new HashMap<>(), low = new HashMap<>();
		final ArrayDeque<Prod> stack = new ArrayDeque<>();
		final Set<Prod> onStack = new HashSet<>();
		final Map<Prod, Integer> comp = new HashMap<>();
		int[] counter = { 0 }, compCount = { 0 };
		for (final Prod root : out.keySet()) {
			if (index.containsKey(root)) {
				continue;
			}
			// Iterative DFS: frames of (node, next edge index).
			final ArrayDeque<Object[]> frames = new ArrayDeque<>();
			frames.push(new Object[] { root, 0 });
			index.put(root, counter[0]);
			low.put(root, counter[0]++);
			stack.push(root);
			onStack.add(root);
			while (!frames.isEmpty()) {
				final Object[] fr = frames.peek();
				final Prod v = (Prod) fr[0];
				final int i = (Integer) fr[1];
				final List<PEdge> vs = out.get(v);
				if (i < vs.size()) {
					fr[1] = i + 1;
					final Prod w = vs.get(i).to;
					if (!index.containsKey(w)) {
						index.put(w, counter[0]);
						low.put(w, counter[0]++);
						stack.push(w);
						onStack.add(w);
						frames.push(new Object[] { w, 0 });
					} else if (onStack.contains(w)) {
						low.put(v, Math.min(low.get(v), index.get(w)));
					}
				} else {
					frames.pop();
					if (!frames.isEmpty()) {
						final Prod u = (Prod) frames.peek()[0];
						low.put(u, Math.min(low.get(u), low.get(v)));
					}
					if (low.get(v).equals(index.get(v))) {
						Prod w;
						do {
							w = stack.pop();
							onStack.remove(w);
							comp.put(w, compCount[0]);
						} while (!w.equals(v));
						compCount[0]++;
					}
				}
			}
		}
		final Map<Integer, List<PEdge>> byComp = new HashMap<>();
		for (final PEdge e : edges) {
			if (comp.get(e.from).equals(comp.get(e.to))) {
				byComp.computeIfAbsent(comp.get(e.from), k -> new ArrayList<>()).add(e);
			}
		}
		return new ArrayList<>(byComp.values());
	}

	/** A path from the starts to the SCC, then a cycle through edges witnessing every Büchi and Streett condition. */
	private List<PEdge> lasso(final Set<Prod> starts, final List<PEdge> scc, final int negated) {
		final Set<Prod> sccNodes = new HashSet<>();
		for (final PEdge e : scc) {
			sccNodes.add(e.from);
		}
		// Shortest path in the product from the starts to the SCC.
		final Map<Prod, PEdge> parent = new HashMap<>();
		final ArrayDeque<Prod> q = new ArrayDeque<>(starts);
		final Set<Prod> seen = new HashSet<>(starts);
		Prod entry = null;
		while (!q.isEmpty()) {
			final Prod p = q.poll();
			if (sccNodes.contains(p)) {
				entry = p;
				break;
			}
			for (final PEdge e : this.pSucc.getOrDefault(p, Collections.<PEdge>emptyList())) {
				if (seen.add(e.to)) {
					parent.put(e.to, e);
					q.add(e.to);
				}
			}
		}
		final List<PEdge> res = new ArrayList<>();
		for (Prod p = entry; parent.containsKey(p); p = parent.get(p).from) {
			res.add(0, parent.get(p));
		}
		this.cycleStart = res.size();
		final List<PEdge> required = new ArrayList<>();
		for (final long[] b : buchi(negated)) {
			for (final PEdge e : scc) {
				if (has(e, b, 1)) {
					required.add(e);
					break;
				}
			}
		}
		for (final long[] st : streett()) {
			for (final PEdge e : scc) {
				if (has(e, st, 1)) {
					required.add(e);
					break;
				}
			}
		}
		if (required.isEmpty()) {
			required.add(firstFrom(scc, entry));
		}
		Prod cur = entry;
		for (final PEdge e : required) {
			res.addAll(within(scc, cur, e.from));
			res.add(e);
			cur = e.to;
		}
		res.addAll(within(scc, cur, entry));
		return res;
	}

	private int cycleStart;

	private static PEdge firstFrom(final List<PEdge> scc, final Prod p) {
		for (final PEdge e : scc) {
			if (e.from.equals(p)) {
				return e;
			}
		}
		throw new IllegalStateException();
	}

	private static List<PEdge> within(final List<PEdge> scc, final Prod from, final Prod to) {
		final List<PEdge> res = new ArrayList<>();
		if (from.equals(to)) {
			return res;
		}
		final Map<Prod, PEdge> parent = new HashMap<>();
		final ArrayDeque<Prod> q = new ArrayDeque<>();
		q.add(from);
		parent.put(from, null);
		while (!q.isEmpty() && !parent.containsKey(to)) {
			final Prod p = q.poll();
			for (final PEdge e : scc) {
				if (e.from.equals(p) && !parent.containsKey(e.to)) {
					parent.put(e.to, e);
					q.add(e.to);
				}
			}
		}
		for (Prod p = to; parent.get(p) != null; p = parent.get(p).from) {
			res.add(0, parent.get(p));
		}
		return res;
	}

	// ---------------------------------------------------------------------
	// Counterexamples.

	private void printHeader() {
		MP.printError(EC.TLC_TEMPORAL_PROPERTY_VIOLATED, this.name);
		MP.printError(EC.TLC_COUNTER_EXAMPLE);
	}

	private TLCState printState(final TLCState s, final Action a, final TLCState prev, final int num) {
		final TLCStateInfo info = a == null && prev == null ? new TLCStateInfo(s)
				: a == null ? new TLCStateInfo(s, Action.UNKNOWN) : new TLCStateInfo(s, a);
		info.stateNumber = num;
		StatePrinter.printInvariantViolationStateTraceState(info, prev, num);
		return s;
	}

	/** Prints the prefix and, if not null, the cycle back to state number backTo. */
	private int printLasso(final Graph g, final List<PNode> prefix, final List<CNode> cycle, final int backTo) {
		printHeader();
		TLCState prev = null;
		int num = 0;
		for (final PNode n : prefix) {
			final TLCState s = g.states.get(n.state);
			if (prev != null && n.action == null && s == prev) {
				continue; // stuttering
			}
			prev = printState(s, n.action, prev, ++num);
		}
		if (cycle != null) {
			printCycle(g, cycle.stream().map(c -> new long[] { c.state }).collect(Collectors.toList()),
					cycle.stream().map(c -> c.action).collect(Collectors.toList()), prev, num, num);
		}
		return EC.TLC_TEMPORAL_PROPERTY_VIOLATED;
	}

	private void printCycle(final Graph g, final List<long[]> states, final List<Action> actions, TLCState prev,
			int num, final int backTo) {
		final int start = num;
		for (int i = 0; i < states.size() - 1; i++) {
			final TLCState s = g.states.get(states.get(i)[0]);
			if (s == prev) {
				continue;
			}
			prev = printState(s, actions.get(i), prev, ++num);
		}
		if (num == start) {
			StatePrinter.printStutteringState(num);
		} else {
			final TLCState back = g.states.get(states.get(states.size() - 1)[0]);
			final Action a = actions.get(actions.size() - 1);
			StatePrinter.printBackToState(backInfo(back, a), backTo);
		}
	}

	/** The step back to an earlier state, labeled by its action even if that state is initial. */
	private static TLCStateInfo backInfo(final TLCState s, final Action a) {
		final Action action = a == null ? Action.UNKNOWN : a;
		final TLCStateInfo info = new TLCStateInfo(s, action);
		info.info = action.getLocation();
		return info;
	}

	private int printProduct(final Graph g, final Prod badInit, final PEdge violEdge, final List<PEdge> lasso) {
		printHeader();
		final List<PEdge> all = new ArrayList<>();
		if (violEdge != null) {
			for (Prod p = violEdge.from; this.pParent.containsKey(p); p = this.pParent.get(p).from) {
				all.add(0, this.pParent.get(p));
			}
			all.add(violEdge);
		}
		final int cycleFrom = all.size() + this.cycleStart;
		all.addAll(lasso);
		final Prod first = !all.isEmpty() ? all.get(0).from : badInit;
		TLCState prev = printState(g.states.get(first.state), null, null, 1);
		int num = 1;
		int back = 1;
		for (int i = 0; i < all.size(); i++) {
			if (i == cycleFrom) {
				back = num;
			}
			if (i == all.size() - 1 && i >= cycleFrom) {
				break; // returns to the start of the cycle
			}
			final PEdge e = all.get(i);
			final TLCState s = g.states.get(e.to.state);
			if (s == prev) {
				continue; // the spec stutters
			}
			prev = printState(s, e.action, prev, ++num);
		}
		final PEdge last = all.isEmpty() ? null : all.get(all.size() - 1);
		if (last == null || num == back) {
			StatePrinter.printStutteringState(num);
		} else {
			StatePrinter.printBackToState(backInfo(g.states.get(last.to.state), last.action), back);
		}
		return EC.TLC_TEMPORAL_PROPERTY_VIOLATED;
	}

	// ---------------------------------------------------------------------

	private int check() {
		final Graph g = buildGraph();
		if (this.exists) {
			inferDomains(g);
		}
		this.cands = product(this.domains.stream().map(Arrays::asList).collect(Collectors.toList()))
				.toArray(new Value[0][]);
		if (!this.body.live.isEmpty() || !this.assumption.live.isEmpty()) {
			collectSpecFairness();
		}
		if (2 * (this.assumption.live.size() + this.body.live.size()) > 62 || 3 * this.specFairness.size() > 63) {
			fail("TLC checks at most 31 liveness conditions under a temporal quantifier.");
		}
		return this.exists ? checkExists(g) : checkForAll(g);
	}

	/**
	 * @return a checker for each property \EE x : F and \AA x : F of the model.
	 *         Fails if TLC cannot check one of them.
	 */
	public static List<TemporalQuantifierChecker> create(final ITool tool) {
		final List<TemporalQuantifierChecker> res = new ArrayList<>();
		for (final Action property : tool.getSpecProcessor().getTemporalQuantifiers()) {
			res.add(new TemporalQuantifierChecker(tool, property));
		}
		return res;
	}

	/** @return the error code of the first violation, or EC.NO_ERROR. */
	public static int check(final List<TemporalQuantifierChecker> checkers) {
		for (final TemporalQuantifierChecker checker : checkers) {
			int res;
			try {
				res = checker.check();
			} catch (TLCRuntimeException e) {
				return MP.printTLCRuntimeException(e);
			}
			if (res != EC.NO_ERROR) {
				return res;
			}
		}
		return EC.NO_ERROR;
	}

	/** Warns that only breadth-first model checking checks \EE and \AA. */
	public static void warnUnchecked(final ITool tool, final String mode) {
		for (final Action property : tool.getSpecProcessor().getTemporalQuantifiers()) {
			MP.printWarning(EC.GENERAL, String.format("%s does not check the property %s (\\EE/\\AA).", mode,
					property.getName()));
		}
	}
}
