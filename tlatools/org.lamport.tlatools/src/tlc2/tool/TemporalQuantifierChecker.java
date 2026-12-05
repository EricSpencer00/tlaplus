package tlc2.tool;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;

import tla2sany.semantic.ASTConstants;
import tla2sany.semantic.ExprNode;
import tla2sany.semantic.ExprOrOpArgNode;
import tla2sany.semantic.FormalParamNode;
import tla2sany.semantic.LetInNode;
import tla2sany.semantic.OpApplNode;
import tla2sany.semantic.OpDefNode;
import tla2sany.semantic.SemanticNode;
import tla2sany.semantic.SymbolNode;
import tlc2.output.EC;
import tlc2.output.MP;
import tlc2.output.StatePrinter;
import tlc2.tool.liveness.LiveExprNode;
import tlc2.tool.liveness.QuantifiedFormula;
import tlc2.tool.liveness.QuantifiedFormula.Acceptor;
import tlc2.util.Context;
import tlc2.value.impl.Enumerable;
import tlc2.value.impl.LazyValue;
import tlc2.value.impl.SetEnumValue;
import tlc2.value.impl.Value;
import tlc2.value.impl.ValueVec;
import util.Assert;
import util.Assert.TLCRuntimeException;

/**
 * Checks properties with temporal quantifiers \EE and \AA on a finite-state
 * model.
 * <p>
 * <b>Prenex form.</b> The property is brought into the form Q x : M, Q being
 * \EE or \AA and M free of quantifiers, using (for x not free in G)
 * (\EE x : F) /\ G == \EE x : (F /\ G), the same for \/, ~\EE x : F ==
 * \AA x : ~F, <>\EE x : F == \EE x : <>F and []\AA x : F == \AA x : []F. A
 * property that needs both quantifiers, or \EE under [] (\AA under <>), is
 * rejected.
 * <p>
 * <b>Values of x.</b> For \AA, a conjunct [](x \in S) of an antecedent fixes
 * the finite set S. For \EE, a conjunct [](x \in S) of M fixes S; otherwise x
 * ranges over the values of conjuncts x \in S of M's initial predicate and of
 * the formulas x = e, x' = e and x' \in S of M on the state graph. A value
 * missing from the latter can only make TLC report a violation of \EE.
 * <p>
 * <b>Formulas.</b> M and the liveness of the specification are any temporal
 * formulas TLC's liveness checking handles, with actions anywhere
 * ({@link Acceptor}: conditions []<>X, <>[]X and <>[]P \/ []<>Q on steps, and
 * a tableau for the rest).
 * <p>
 * <b>\AA x : M</b> is violated iff some behavior and values of x satisfy the
 * spec's liveness and ~M: the checker searches the product of the state graph,
 * the values of x and the tableau of SpecLiveness /\ ~M for an accepting lasso.
 * <p>
 * <b>\EE x : M</b> is violated iff some behavior of the spec has no values of
 * x, possibly with extra steps changing only x (\EE ignores stuttering), that
 * satisfy M. The values of x and the tableau nodes of M form an automaton over
 * the spec's steps; the checker complements it. For a prefix u, W(u) is the set
 * of automaton states runs can end in (subset construction); W(u) empty with a
 * fair continuation is a violation. For a lasso u c^w, the profile of c maps
 * pairs of automaton states to the event sets runs over c see; profiles compose
 * and are finitely many, and W(u) and the profile decide whether u c^w has an
 * accepting run (Ramsey-based complementation). From every <<state, spec
 * tableau node>> of the subset construction, the checker enumerates the
 * profiles of the closed walks that satisfy the spec's liveness.
 * <p>
 * Each x is bound in the evaluation context to a {@link Binding}, which
 * {@link tlc2.tool.impl.Spec#lookup} resolves to the value of x in the state
 * being read; ENABLED tries all next values ({@link EnabledChoices}).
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

	private static final class Formula {
		final ExprNode expr;
		final Context con;

		Formula(final ExprNode expr, final Context con) {
			this.expr = expr;
			this.con = con;
		}
	}

	private final ITool tool;
	private final String name;
	private final ExprNode root;
	private Boolean exists; // null until the first quantifier
	private final List<Binding> bindings = new ArrayList<>();
	private final List<FormalParamNode> params = new ArrayList<>();
	private final List<Set<Value>> closed = new ArrayList<>(); // [](x \in S)
	private final List<Set<Value>> open = new ArrayList<>(); // x \in S in the initial predicate
	private final List<Formula> leaves = new ArrayList<>();
	private final LiveExprNode matrix;

	private TemporalQuantifierChecker(final ITool tool, final Action property) {
		this.tool = tool;
		this.name = property.getName().toString();
		this.root = (ExprNode) property.pred;
		this.matrix = convert(fromReachable(this.root, property.con), this.startCon, true, false, false, true, false);
		if (this.exists == null) {
			fail("The property contains no temporal quantifier.");
		}
		for (int i = 0; i < this.params.size(); i++) {
			if (!this.exists && this.closed.get(i) == null) {
				fail(String.format("TLC checks \\AA %s only if an antecedent contains a conjunct [](%s \\in S) "
						+ "for a finite set S.", this.params.get(i).getName(), this.params.get(i).getName()));
			}
		}
	}

	/**
	 * [](\EE x : F) and [](P => \EE x : F), P a state predicate: every suffix of a
	 * behavior that starts in a P-state satisfies \EE x : F. Suffixes of the
	 * spec's behaviors are its behaviors from reachable states (its liveness is a
	 * property of suffixes, as fairness is), so the checker checks \EE x : F from
	 * every reachable P-state.
	 */
	private ExprNode fromReachable(final ExprNode e, final Context c) {
		this.startCon = c;
		ExprNode x = e;
		Context cx = c;
		for (OpDefNode odn; (odn = definition(x)) != null || opcode(x) == ToolGlobals.OPCODE_nop;) {
			if (odn != null) {
				cx = this.tool.getOpContext(odn, ((OpApplNode) x).getArgs(), cx, false);
				x = odn.getBody();
			} else {
				x = arg(x, 0);
			}
		}
		if (opcode(x) != ToolGlobals.OPCODE_box) {
			return e;
		}
		ExprNode inner = arg(x, 0);
		Context ci = cx;
		Formula start = null;
		while (true) {
			final OpDefNode odn = definition(inner);
			if (odn != null && containsQuantifier(inner)) {
				ci = this.tool.getOpContext(odn, ((OpApplNode) inner).getArgs(), ci, false);
				inner = odn.getBody();
			} else if (opcode(inner) == ToolGlobals.OPCODE_nop) {
				inner = arg(inner, 0);
			} else if (opcode(inner) == ToolGlobals.OPCODE_implies && start == null
					&& !containsQuantifier(arg(inner, 0))
					&& this.tool.getLevelBound(arg(inner, 0), ci, this.tool.getId()) <= 1) {
				start = new Formula(arg(inner, 0), ci);
				inner = arg(inner, 1);
			} else {
				break;
			}
		}
		if (opcode(inner) != ToolGlobals.OPCODE_te) {
			return e;
		}
		this.fromReachable = true;
		this.start = start;
		this.startCon = ci;
		return inner;
	}

	private Context startCon;
	private boolean fromReachable;
	private Formula start;

	private void fail(final String reason) {
		Assert.fail(EC.TLC_LIVE_CANNOT_HANDLE_FORMULA, this.root + "\n" + reason);
	}

	private static int opcode(final SemanticNode e) {
		return e instanceof OpApplNode ? BuiltInOPs.getOpCode(((OpApplNode) e).getOperator().getName()) : -1;
	}

	private static ExprNode arg(final ExprNode e, final int i) {
		return (ExprNode) ((OpApplNode) e).getArgs()[i];
	}

	private static OpDefNode definition(final ExprNode e) {
		if (e instanceof OpApplNode && opcode(e) == 0) {
			final SymbolNode op = ((OpApplNode) e).getOperator();
			if (op.getKind() == ASTConstants.UserDefinedOpKind && ((OpDefNode) op).getBody() != null
					&& !((OpDefNode) op).getInRecursive()) {
				return (OpDefNode) op;
			}
		}
		return null;
	}

	/** @return true iff e contains \EE or \AA, possibly in operator definitions. */
	public static boolean containsQuantifier(final SemanticNode e) {
		return containsQuantifier(e, Collections.newSetFromMap(new IdentityHashMap<>()));
	}

	private static boolean containsQuantifier(final SemanticNode e, final Set<SemanticNode> seen) {
		if (e == null || !seen.add(e)) {
			return false;
		}
		final int opcode = opcode(e);
		if (opcode == ToolGlobals.OPCODE_te || opcode == ToolGlobals.OPCODE_tf) {
			return true;
		}
		if (e instanceof OpApplNode) {
			final SymbolNode op = ((OpApplNode) e).getOperator();
			if (op instanceof OpDefNode && ((OpDefNode) op).getBody() != null
					&& containsQuantifier(((OpDefNode) op).getBody(), seen)) {
				return true;
			}
			for (final ExprOrOpArgNode a : ((OpApplNode) e).getArgs()) {
				if (containsQuantifier(a, seen)) {
					return true;
				}
			}
		} else if (e instanceof LetInNode) {
			return containsQuantifier(((LetInNode) e).getBody(), seen);
		}
		return false;
	}

	/**
	 * Converts e to a formula tree, hoisting quantifiers.
	 *
	 * @param pos      e occurs positively
	 * @param inAlways e occurs under an effective []
	 * @param inEvent  e occurs under an effective <>
	 * @param chain    e is reached from the property through /\, antecedents of
	 *                 => and [] only (for finding x \in S)
	 * @param boxed    a [] is on that chain
	 */
	private LiveExprNode convert(final ExprNode e, final Context c, final boolean pos, final boolean inAlways,
			final boolean inEvent, final boolean chain, final boolean boxed) {
		if (!containsQuantifier(e)) {
			if (this.exists != null) {
				if (chain) {
					scanDomain(e, c, pos, boxed);
				}
				this.leaves.add(new Formula(e, c));
			}
			return QuantifiedFormula.of(this.tool, e, c);
		}
		final OpDefNode odn = definition(e);
		if (odn != null) {
			return convert(odn.getBody(), this.tool.getOpContext(odn, ((OpApplNode) e).getArgs(), c, false), pos,
					inAlways, inEvent, chain, boxed);
		}
		switch (opcode(e)) {
		case ToolGlobals.OPCODE_nop:
			return convert(arg(e, 0), c, pos, inAlways, inEvent, chain, boxed);
		case ToolGlobals.OPCODE_te:
		case ToolGlobals.OPCODE_tf: {
			final boolean effExists = (opcode(e) == ToolGlobals.OPCODE_te) == pos;
			if (this.exists == null) {
				this.exists = effExists;
			} else if (this.exists != effExists) {
				fail("TLC does not check properties that need both \\EE and \\AA.");
			}
			if (effExists && inAlways) {
				fail("TLC does not check \\EE under [] (or \\AA under <>): the values of the hidden variables "
						+ "would depend on the suffix.");
			}
			if (!effExists && inEvent) {
				fail("TLC does not check \\AA under <> (or \\EE under []).");
			}
			Context c1 = c;
			for (final FormalParamNode x : ((OpApplNode) e).getUnbdedQuantSymbols()) {
				final Binding b = new Binding();
				this.bindings.add(b);
				this.params.add(x);
				this.closed.add(null);
				this.open.add(null);
				c1 = c1.cons(x, b);
			}
			return convert(arg(e, 0), c1, pos, inAlways, inEvent, chain, boxed);
		}
		case ToolGlobals.OPCODE_cl:
		case ToolGlobals.OPCODE_land: {
			LiveExprNode res = null;
			for (final ExprOrOpArgNode a : ((OpApplNode) e).getArgs()) {
				final LiveExprNode x = convert((ExprNode) a, c, pos, inAlways, inEvent, chain, boxed);
				res = res == null ? x : QuantifiedFormula.and(res, x);
			}
			return res;
		}
		case ToolGlobals.OPCODE_dl:
		case ToolGlobals.OPCODE_lor: {
			LiveExprNode res = null;
			for (final ExprOrOpArgNode a : ((OpApplNode) e).getArgs()) {
				final LiveExprNode x = convert((ExprNode) a, c, pos, inAlways, inEvent, false, boxed);
				res = res == null ? x : QuantifiedFormula.or(res, x);
			}
			return res;
		}
		case ToolGlobals.OPCODE_lnot:
			return QuantifiedFormula.not(convert(arg(e, 0), c, !pos, inAlways, inEvent, false, boxed));
		case ToolGlobals.OPCODE_implies:
			return QuantifiedFormula.or(
					QuantifiedFormula.not(convert(arg(e, 0), c, !pos, inAlways, inEvent, chain, boxed)),
					convert(arg(e, 1), c, pos, inAlways, inEvent, false, boxed));
		case ToolGlobals.OPCODE_box:
			return QuantifiedFormula.always(convert(arg(e, 0), c, pos, inAlways || pos, inEvent || !pos, chain, true));
		case ToolGlobals.OPCODE_diamond:
			return QuantifiedFormula
					.eventually(convert(arg(e, 0), c, pos, inAlways || !pos, inEvent || pos, false, boxed));
		case ToolGlobals.OPCODE_leadto: {
			// a ~> b == [](~a \/ <>b)
			final LiveExprNode a = convert(arg(e, 0), c, !pos, true, true, false, boxed);
			final LiveExprNode b = convert(arg(e, 1), c, pos, true, true, false, boxed);
			return QuantifiedFormula
					.always(QuantifiedFormula.or(QuantifiedFormula.not(a), QuantifiedFormula.eventually(b)));
		}
		default:
			fail("TLC cannot move the temporal quantifiers out of:\n" + e);
			return null;
		}
	}

	/** Records x \in S found through /\, => antecedents and [] in a quantifier-free formula. */
	private void scanDomain(final ExprNode e, final Context c, final boolean pos, final boolean boxed) {
		final OpDefNode odn = definition(e);
		if (odn != null && this.tool.getLevelBound(e, c, this.tool.getId()) > 0) {
			scanDomain(odn.getBody(), this.tool.getOpContext(odn, ((OpApplNode) e).getArgs(), c, false), pos, boxed);
			return;
		}
		switch (opcode(e)) {
		case ToolGlobals.OPCODE_cl:
		case ToolGlobals.OPCODE_land:
			for (final ExprOrOpArgNode a : ((OpApplNode) e).getArgs()) {
				scanDomain((ExprNode) a, c, pos, boxed);
			}
			return;
		case ToolGlobals.OPCODE_nop:
			scanDomain(arg(e, 0), c, pos, boxed);
			return;
		case ToolGlobals.OPCODE_implies:
			scanDomain(arg(e, 0), c, !pos, boxed);
			return;
		case ToolGlobals.OPCODE_box:
			scanDomain(arg(e, 0), c, pos, true);
			return;
		case ToolGlobals.OPCODE_in: {
			final int i = boundIndex(arg(e, 0), c);
			if (i < 0 || pos != this.exists) {
				return;
			}
			final Value set;
			try {
				set = (Value) this.tool.eval(arg(e, 1), c, TLCState.Empty);
			} catch (TLCRuntimeException | EvalException ex) {
				return;
			}
			if (!(set instanceof Enumerable) || !set.isFinite()) {
				return;
			}
			final Set<Value> vals = new LinkedHashSet<>(Arrays.asList(elements(set)));
			if (boxed) {
				this.closed.set(i, intersect(this.closed.get(i), vals));
			} else {
				this.open.set(i, intersect(this.open.get(i), vals));
			}
			return;
		}
		default:
			return;
		}
	}

	private static Set<Value> intersect(final Set<Value> a, final Set<Value> b) {
		if (a == null) {
			return b;
		}
		final Set<Value> res = new LinkedHashSet<>(a);
		res.retainAll(b);
		return res;
	}

	private static Value[] elements(final Value set) {
		final ValueVec vv = ((SetEnumValue) set.toSetEnum()).elems;
		final Value[] res = new Value[vv.size()];
		for (int j = 0; j < vv.size(); j++) {
			res[j] = vv.elementAt(j);
		}
		return res;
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
	// Values of hidden variables of \EE without [](x \in S): x = e, x' = e, x' \in S.

	private final List<Formula> assigns = new ArrayList<>();

	private void collectAssigns(final ExprNode expr, final Context c, final int depth) {
		if (depth > 64) {
			return;
		}
		if (expr instanceof LetInNode) {
			collectAssigns(((LetInNode) expr).getBody(), c, depth + 1);
			return;
		}
		if (!(expr instanceof OpApplNode)) {
			return;
		}
		final int opcode = opcode(expr);
		if ((opcode == ToolGlobals.OPCODE_eq || opcode == ToolGlobals.OPCODE_in) && targetOf(expr, c) >= 0) {
			this.assigns.add(new Formula(expr, c));
		}
		final OpDefNode odn = definition(expr);
		if (odn != null) {
			collectAssigns(odn.getBody(), this.tool.getOpContext(odn, ((OpApplNode) expr).getArgs(), c, false),
					depth + 1);
		}
		for (final ExprOrOpArgNode a : ((OpApplNode) expr).getArgs()) {
			if (a instanceof ExprNode) {
				collectAssigns((ExprNode) a, c, depth + 1);
			}
		}
	}

	private int targetOf(final ExprNode eq, final Context c) {
		ExprNode lhs = arg(eq, 0);
		if (opcode(lhs) == ToolGlobals.OPCODE_prime) {
			lhs = arg(lhs, 0);
		}
		return boundIndex(lhs, c);
	}

	private static final int MAX_INFERRED = 1_000;

	private void inferDomains(final Graph g) {
		final int n = this.params.size();
		final List<Set<Value>> vals = new ArrayList<>();
		boolean needed = false;
		for (int i = 0; i < n; i++) {
			if (this.closed.get(i) != null) {
				vals.add(new LinkedHashSet<>(this.closed.get(i)));
			} else {
				needed = true;
				vals.add(this.open.get(i) == null ? new LinkedHashSet<>() : new LinkedHashSet<>(this.open.get(i)));
			}
		}
		if (needed) {
			for (final Formula f : this.leaves) {
				collectAssigns(f.expr, f.con, 0);
			}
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
							bindStep(t, s, t, s1);
							for (final Formula f : this.assigns) {
								changed |= addValues(vals, f, s, s1);
							}
						}
					}
				}
			}
		}
		this.domains = new ArrayList<>();
		for (int i = 0; i < n; i++) {
			if (vals.get(i).isEmpty()) {
				fail(String.format("TLC cannot determine the values of %s; add a conjunct [](%s \\in S).",
						this.params.get(i).getName(), this.params.get(i).getName()));
			}
			this.domains.add(new ArrayList<>(vals.get(i)));
		}
	}

	private boolean addValues(final List<Set<Value>> vals, final Formula f, final TLCState s, final TLCState s1) {
		final int i = targetOf(f.expr, f.con);
		if (this.closed.get(i) != null) {
			return false;
		}
		final Value rhs;
		try {
			rhs = (Value) this.tool.eval(arg(f.expr, 1), f.con, s, s1, EvalControl.Clear);
		} catch (TLCRuntimeException | EvalException | NullPointerException e) {
			// E.g. x' = Head(q) where the action requires q # <<>>.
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
			fail(String.format("%s takes more than %d values; add a conjunct [](%s \\in S) for a finite set S.",
					this.params.get(i).getName(), MAX_INFERRED, this.params.get(i).getName()));
		}
		return changed;
	}

	private static List<List<Value>> bootstrap(final List<Set<Value>> vals) {
		final List<List<Value>> res = new ArrayList<>();
		for (final Set<Value> v : vals) {
			res.add(v.isEmpty() ? Collections.singletonList((Value) null) : new ArrayList<>(v));
		}
		return res;
	}

	private static List<Value[]> product(final List<? extends List<Value>> sets) {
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

	private List<List<Value>> domains;
	private Value[][] cands;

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
			b.next = t1 == null ? null : t1[i];
			b.curState = s;
			b.nextState = s1;
			b.enabled = false;
		}
	}

	/** ENABLED: every candidate tuple as the next values. */
	private final EnabledChoices.Choices choices = new EnabledChoices.Choices() {
		private Value[] savedNext;
		private boolean savedEnabled;

		@Override
		public int size() {
			return cands.length;
		}

		@Override
		public void select(final int i) {
			if (this.savedNext == null) {
				this.savedNext = new Value[bindings.size()];
				for (int j = 0; j < bindings.size(); j++) {
					this.savedNext[j] = bindings.get(j).next;
				}
				this.savedEnabled = !bindings.isEmpty() && bindings.get(0).enabled;
			}
			for (int j = 0; j < bindings.size(); j++) {
				bindings.get(j).next = cands[i][j];
				bindings.get(j).enabled = true;
			}
		}

		@Override
		public void done() {
			if (this.savedNext == null) {
				return;
			}
			for (int j = 0; j < bindings.size(); j++) {
				bindings.get(j).next = this.savedNext[j];
				bindings.get(j).enabled = this.savedEnabled;
			}
			this.savedNext = null;
		}
	};

	/** States of the hidden automaton: candidate tuple t and tableau node k, as t * K + k. */
	private int K;

	private boolean stateOk(final Acceptor acc, final int k, final TLCState s, final int t) {
		bindState(this.cands[t], s);
		return acc.stateOk(this.tool, k, s);
	}

	/** s1 is distinct from s, also for stuttering steps. */
	private boolean stepOk(final Acceptor acc, final int k, final TLCState s, final int t, final TLCState s1,
			final int t1) {
		bindStep(this.cands[t], s, this.cands[t1], s1);
		return acc.stepOk(this.tool, k, s, s1);
	}

	private long events(final Acceptor acc, final int k, final TLCState s, final int t, final TLCState s1,
			final int t1) {
		bindStep(this.cands[t], s, this.cands[t1], s1);
		return acc.events(this.tool, k, s, s1, 0);
	}

	// ---------------------------------------------------------------------
	// The state graph.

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
		final List<Long> order = new ArrayList<>(); // breadth-first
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
			g.order.add(fp);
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

	/** The spec's liveness as a formula, TRUE if it has none. */
	private LiveExprNode specLiveness() {
		LiveExprNode res = QuantifiedFormula.truth();
		for (final Action a : this.tool.getTemporals()) {
			res = QuantifiedFormula.and(res, QuantifiedFormula.of(this.tool, (ExprNode) a.pred, a.con));
		}
		return res;
	}

	// ---------------------------------------------------------------------
	// \EE: subset construction and profiles.

	/** Cells (a, b) of a letter or profile: the event sets of runs from a to b. */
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

	private Acceptor body; // M
	private Acceptor spec; // the spec's liveness
	private final Map<Long, Map<Long, Profile>> letters = new HashMap<>();

	private int n() {
		return this.cands.length * this.K;
	}

	/** Successors (automaton state, tuple) of automaton state a on the step s -> s1. */
	private List<int[]> steps(final TLCState s, final int a, final TLCState s1) {
		final int t = a / this.K, k = a % this.K;
		final List<int[]> res = new ArrayList<>();
		for (int t1 = 0; t1 < this.cands.length; t1++) {
			if (!stepOk(this.body, k, s, t, s1, t1)) {
				continue;
			}
			for (final int k1 : this.body.next(k)) {
				if (stateOk(this.body, k1, s1, t1)) {
					res.add(new int[] { t1 * this.K + k1, t1 });
				}
			}
		}
		return res;
	}

	/**
	 * The letter of the spec step s -> s1: runs from a to b that take steps
	 * changing only the hidden variables at s and then the step to s1.
	 */
	private Profile letter(final Graph g, final long s, final long s1) {
		final Map<Long, Profile> fromS = this.letters.computeIfAbsent(s, x -> new HashMap<>());
		Profile p = fromS.get(s1);
		if (p != null) {
			return p;
		}
		final int n = n();
		final TLCState st = g.states.get(s);
		final TLCState copy = st.copy();
		final TLCState st1 = s == s1 ? copy : g.states.get(s1);
		final long[][] cells = new long[n * n][];
		for (int a = 0; a < n; a++) {
			final Map<Integer, Set<Long>> reach = new HashMap<>();
			final ArrayDeque<long[]> todo = new ArrayDeque<>();
			reach.computeIfAbsent(a, x -> new HashSet<>()).add(0L);
			todo.add(new long[] { a, 0L });
			while (!todo.isEmpty()) {
				final long[] cur = todo.poll();
				final int b = (int) cur[0];
				for (final int[] b1 : steps(st, b, copy)) {
					final long f = cur[1] | events(this.body, b % this.K, st, b / this.K, copy, b1[1]);
					if (reach.computeIfAbsent(b1[0], x -> new HashSet<>()).add(f)) {
						todo.add(new long[] { b1[0], f });
					}
				}
			}
			final Map<Integer, Set<Long>> row = new HashMap<>();
			for (final Map.Entry<Integer, Set<Long>> e : reach.entrySet()) {
				final int b = e.getKey();
				for (final int[] c : steps(st, b, st1)) {
					final long f = events(this.body, b % this.K, st, b / this.K, st1, c[1]);
					final Set<Long> cell = row.computeIfAbsent(c[0], x -> new HashSet<>());
					for (final long f0 : e.getValue()) {
						cell.add(f0 | f);
					}
				}
			}
			for (final Map.Entry<Integer, Set<Long>> e : row.entrySet()) {
				cells[a * n + e.getKey()] = toArray(e.getValue());
			}
		}
		p = new Profile(cells);
		fromS.put(s1, p);
		return p;
	}

	private Profile compose(final Profile p, final Profile q) {
		final int n = n();
		final long[][] cells = new long[n * n][];
		for (int a = 0; a < n; a++) {
			for (int c = 0; c < n; c++) {
				Set<Long> cell = null;
				for (int b = 0; b < n; b++) {
					final long[] x = p.cells[a * n + b];
					final long[] y = q.cells[b * n + c];
					if (x == null || y == null) {
						continue;
					}
					if (cell == null) {
						cell = new HashSet<>();
					}
					for (final long f : x) {
						for (final long h : y) {
							cell.add(f | h);
						}
					}
				}
				cells[a * n + c] = toArray(cell);
			}
		}
		return new Profile(cells);
	}

	private BitSet post(final BitSet w, final Profile p) {
		final int n = n();
		final BitSet res = new BitSet(n);
		for (int a = w.nextSetBit(0); a >= 0; a = w.nextSetBit(a + 1)) {
			for (int c = 0; c < n; c++) {
				if (p.cells[a * n + c] != null) {
					res.set(c);
				}
			}
		}
		return res;
	}

	/** @return true iff some run from w is accepting on the cycle with profile p, repeated forever. */
	private boolean cycleAccepts(final BitSet w, final Profile p) {
		final int n = n();
		final BitSet reach = (BitSet) w.clone();
		BitSet frontier = (BitSet) w.clone();
		while (!frontier.isEmpty()) {
			final BitSet next = post(frontier, p);
			next.andNot(reach);
			reach.or(next);
			frontier = next;
		}
		for (int v = reach.nextSetBit(0); v >= 0; v = reach.nextSetBit(v + 1)) {
			final Set<List<Long>> seen = new HashSet<>();
			final ArrayDeque<long[]> todo = new ArrayDeque<>();
			todo.add(new long[] { v, 0L });
			while (!todo.isEmpty()) {
				final long[] cur = todo.poll();
				for (int u = 0; u < n; u++) {
					final long[] cell = p.cells[(int) cur[0] * n + u];
					if (cell == null) {
						continue;
					}
					for (final long h : cell) {
						final long f = cur[1] | h;
						if (u == v && this.body.accepts(f, 0)) {
							return true;
						}
						if (seen.add(Arrays.asList((long) u, f))) {
							todo.add(new long[] { u, f });
						}
					}
				}
			}
		}
		return false;
	}

	/** A node of the subset construction: state, spec tableau node, witnesses. */
	private static final class PNode {
		final long state;
		final int j;
		final BitSet w;
		final PNode parent;
		final Action action;

		PNode(final long state, final int j, final BitSet w, final PNode parent, final Action action) {
			this.state = state;
			this.j = j;
			this.w = w;
			this.parent = parent;
			this.action = action;
		}
	}

	/** A closed-walk search node: state, spec tableau node, profile, spec events. */
	private static final class CNode {
		final long state;
		final int j;
		final Profile p;
		final long ev;
		final CNode parent;
		final Action action;

		CNode(final long state, final int j, final Profile p, final long ev, final CNode parent, final Action action) {
			this.state = state;
			this.j = j;
			this.p = p;
			this.ev = ev;
			this.parent = parent;
			this.action = action;
		}

		List<Object> key() {
			return Arrays.asList(this.state, this.j, this.p, this.ev);
		}
	}

	/** Steps {s1, j1, edge index, events} of the spec's product with its liveness tableau from (s, j). */
	private List<long[]> specSteps(final Graph g, final long s, final int j) {
		final List<long[]> res = new ArrayList<>();
		final TLCState st = g.states.get(s);
		int i = 0;
		for (final Edge e : g.succ.get(s)) {
			final TLCState st1 = e.to == s ? st.copy() : g.states.get(e.to);
			if (this.spec.stepOk(this.tool, j, st, st1)) {
				final long ev = this.spec.events(this.tool, j, st, st1, 0);
				for (final int j1 : this.spec.next(j)) {
					if (this.spec.stateOk(this.tool, j1, st1)) {
						res.add(new long[] { e.to, j1, i, ev });
					}
				}
			}
			i++;
		}
		return res;
	}

	private int checkExists(final Graph g) {
		this.body = new Acceptor(this.matrix);
		this.spec = new Acceptor(specLiveness());
		this.K = this.body.nodes();
		final int n = n();
		final Map<List<Long>, List<PNode>> byState = new HashMap<>();
		final Set<List<Object>> seen = new HashSet<>();
		final ArrayDeque<PNode> queue = new ArrayDeque<>();
		for (final long s0 : this.fromReachable ? g.order : g.inits) {
			final TLCState st = g.states.get(s0);
			if (this.start != null) {
				final Object v = this.tool.eval(this.start.expr, this.start.con, st);
				if (!(v instanceof tlc2.value.IBoolValue) || !((tlc2.value.IBoolValue) v).getVal()) {
					continue;
				}
			}
			final BitSet w = new BitSet(n);
			for (int t = 0; t < this.cands.length; t++) {
				for (final int k : this.body.initNodes()) {
					if (stateOk(this.body, k, st, t)) {
						w.set(t * this.K + k);
					}
				}
			}
			for (final int j : this.spec.initNodes()) {
				if (this.spec.stateOk(this.tool, j, st)
						&& enqueue(new PNode(s0, j, w, null, null), seen, queue, byState)) {
					return EC.TLC_TEMPORAL_PROPERTY_VIOLATED;
				}
			}
		}
		while (!queue.isEmpty()) {
			final PNode pn = queue.poll();
			for (final long[] st : specSteps(g, pn.state, pn.j)) {
				final Edge e = g.succ.get(pn.state).get((int) st[2]);
				final PNode pn1 = new PNode(st[0], (int) st[1], post(pn.w, letter(g, pn.state, st[0])), pn, e.action);
				if (enqueue(pn1, seen, queue, byState)) {
					return EC.TLC_TEMPORAL_PROPERTY_VIOLATED;
				}
			}
		}
		if (this.body.width() == 0) {
			return EC.NO_ERROR;
		}
		for (final Map.Entry<List<Long>, List<PNode>> entry : byState.entrySet()) {
			final long s = entry.getKey().get(0);
			final int j = entry.getKey().get(1).intValue();
			final Set<List<Object>> visited = new HashSet<>();
			final ArrayDeque<CNode> cq = new ArrayDeque<>();
			for (final long[] st : specSteps(g, s, j)) {
				final CNode c = new CNode(st[0], (int) st[1], letter(g, s, st[0]), st[3], null,
						g.succ.get(s).get((int) st[2]).action);
				if (visited.add(c.key())) {
					cq.add(c);
				}
			}
			while (!cq.isEmpty()) {
				final CNode c = cq.poll();
				if (c.state == s && c.j == j && this.spec.accepts(c.ev, 0)) {
					for (final PNode pn : entry.getValue()) {
						if (!cycleAccepts(pn.w, c.p)) {
							return printExists(g, path(pn), cycle(c), 0);
						}
					}
				}
				for (final long[] st : specSteps(g, c.state, c.j)) {
					final CNode c1 = new CNode(st[0], (int) st[1], compose(c.p, letter(g, c.state, st[0])),
							c.ev | st[3], c, g.succ.get(c.state).get((int) st[2]).action);
					if (visited.add(c1.key())) {
						cq.add(c1);
					}
				}
			}
		}
		return EC.NO_ERROR;
	}

	/** @return true iff pn has no witness and a fair continuation, and the violation has been printed. */
	private boolean enqueue(final PNode pn, final Set<List<Object>> seen, final ArrayDeque<PNode> queue,
			final Map<List<Long>, List<PNode>> byState) {
		if (pn.w.isEmpty()) {
			final List<PEdge> lasso = specLasso(this.graph, pn.state, pn.j);
			if (lasso == null) {
				return false; // no behavior of the spec extends this prefix
			}
			final List<CNode> cont = new ArrayList<>();
			CNode prev = null;
			for (final PEdge e : lasso) {
				prev = new CNode(e.to.get(0), e.to.get(1).intValue(), null, 0, prev, e.action);
				cont.add(prev);
			}
			printExists(this.graph, path(pn), cont, this.cycleStart);
			return true;
		}
		if (seen.add(Arrays.asList(pn.state, pn.j, pn.w))) {
			queue.add(pn);
			byState.computeIfAbsent(Arrays.asList(pn.state, (long) pn.j), x -> new ArrayList<>()).add(pn);
		}
		return false;
	}

	/** An accepting lasso of the spec's product with its liveness tableau from (s, j), or null. */
	private List<PEdge> specLasso(final Graph g, final long s, final int j) {
		final List<PEdge> edges = new ArrayList<>();
		final Map<List<Long>, List<PEdge>> out = new HashMap<>();
		final ArrayDeque<List<Long>> q = new ArrayDeque<>();
		final Set<List<Long>> seen = new HashSet<>();
		final List<Long> start = Arrays.asList(s, (long) j);
		q.add(start);
		seen.add(start);
		while (!q.isEmpty()) {
			final List<Long> u = q.poll();
			final List<PEdge> outs = new ArrayList<>();
			for (final long[] st : specSteps(g, u.get(0), u.get(1).intValue())) {
				final List<Long> v = Arrays.asList(st[0], st[1]);
				final PEdge e = new PEdge(u, v, g.succ.get(u.get(0)).get((int) st[2]).action, st[3]);
				outs.add(e);
				edges.add(e);
				if (seen.add(v)) {
					q.add(v);
				}
			}
			out.put(u, outs);
		}
		return lasso(Collections.singleton(start), out, edges, this.spec.constraints(0));
	}

	private static List<PNode> path(PNode pn) {
		final List<PNode> res = new ArrayList<>();
		for (; pn != null; pn = pn.parent) {
			res.add(0, pn);
		}
		return res;
	}

	private static List<CNode> cycle(CNode c) {
		final List<CNode> res = new ArrayList<>();
		for (; c != null; c = c.parent) {
			res.add(0, c);
		}
		return res;
	}

	// ---------------------------------------------------------------------
	// Accepting lassos in a finite graph (\AA, and continuations for \EE).

	private static final class PEdge {
		final List<Long> from;
		final List<Long> to;
		final Action action;
		final long events;

		PEdge(final List<Long> from, final List<Long> to, final Action action, final long events) {
			this.from = from;
			this.to = to;
			this.action = action;
			this.events = events;
		}
	}

	private int cycleStart;

	/**
	 * @return a path from the starts followed by a cycle (from index cycleStart
	 *         on) satisfying the constraints (see Acceptor#constraints), or null.
	 */
	private List<PEdge> lasso(final Set<List<Long>> starts, final Map<List<Long>, List<PEdge>> out,
			final List<PEdge> edges, final List<long[]> constraints) {
		final List<PEdge> allowed = new ArrayList<>();
		for (final PEdge e : edges) {
			boolean ok = true;
			for (final long[] c : constraints) {
				if (c.length == 2 && c[0] == -1 && (e.events & c[1]) != 0) {
					ok = false;
				}
			}
			if (ok) {
				allowed.add(e);
			}
		}
		final List<PEdge> scc = findScc(allowed, constraints);
		if (scc == null) {
			return null;
		}
		final Set<List<Long>> sccNodes = new HashSet<>();
		for (final PEdge e : scc) {
			sccNodes.add(e.from);
		}
		final Map<List<Long>, PEdge> parent = new HashMap<>();
		final ArrayDeque<List<Long>> q = new ArrayDeque<>(starts);
		final Set<List<Long>> seen = new HashSet<>(starts);
		List<Long> entry = null;
		while (!q.isEmpty()) {
			final List<Long> p = q.poll();
			if (sccNodes.contains(p)) {
				entry = p;
				break;
			}
			for (final PEdge e : out.getOrDefault(p, Collections.emptyList())) {
				if (seen.add(e.to)) {
					parent.put(e.to, e);
					q.add(e.to);
				}
			}
		}
		if (entry == null) {
			return null;
		}
		final List<PEdge> res = new ArrayList<>();
		for (List<Long> p = entry; parent.containsKey(p); p = parent.get(p).from) {
			res.add(0, parent.get(p));
		}
		this.cycleStart = res.size();
		final List<PEdge> required = new ArrayList<>();
		for (final long[] c : constraints) {
			final long mask = c.length == 1 ? c[0] : c.length == 3 ? c[1] : 0;
			if (mask == 0) {
				continue;
			}
			for (final PEdge e : scc) {
				if ((e.events & mask) != 0) {
					required.add(e);
					break;
				}
			}
		}
		if (required.isEmpty()) {
			for (final PEdge e : scc) {
				if (e.from.equals(entry)) {
					required.add(e);
					break;
				}
			}
		}
		List<Long> cur = entry;
		for (final PEdge e : required) {
			res.addAll(within(scc, cur, e.from));
			res.add(e);
			cur = e.to;
		}
		res.addAll(within(scc, cur, entry));
		return res;
	}

	private List<PEdge> findScc(final List<PEdge> edges, final List<long[]> constraints) {
		for (final List<PEdge> scc : sccs(edges)) {
			final List<PEdge> res = checkScc(scc, constraints);
			if (res != null) {
				return res;
			}
		}
		return null;
	}

	private List<PEdge> checkScc(final List<PEdge> scc, final List<long[]> constraints) {
		for (final long[] c : constraints) {
			if (c.length == 1) {
				boolean found = false;
				for (final PEdge e : scc) {
					found |= (e.events & c[0]) != 0;
				}
				if (!found) {
					return null;
				}
			}
		}
		for (final long[] c : constraints) {
			if (c.length == 3) {
				boolean good = false, bad = false;
				for (final PEdge e : scc) {
					good |= (e.events & c[1]) != 0;
					bad |= (e.events & c[2]) != 0;
				}
				if (!good && bad) {
					// Q never, ~P infinitely often: drop the steps violating P and retry.
					final List<PEdge> rest = new ArrayList<>();
					for (final PEdge e : scc) {
						if ((e.events & c[2]) == 0) {
							rest.add(e);
						}
					}
					return findScc(rest, constraints);
				}
			}
		}
		return scc;
	}

	/** Tarjan's algorithm; the edge sets of the nontrivial SCCs. */
	private static List<List<PEdge>> sccs(final List<PEdge> edges) {
		final Map<List<Long>, List<PEdge>> out = new HashMap<>();
		for (final PEdge e : edges) {
			out.computeIfAbsent(e.from, k -> new ArrayList<>()).add(e);
			out.computeIfAbsent(e.to, k -> new ArrayList<>());
		}
		final Map<List<Long>, Integer> index = new HashMap<>(), low = new HashMap<>(), comp = new HashMap<>();
		final ArrayDeque<List<Long>> stack = new ArrayDeque<>();
		final Set<List<Long>> onStack = new HashSet<>();
		int counter = 0, compCount = 0;
		for (final List<Long> root : out.keySet()) {
			if (index.containsKey(root)) {
				continue;
			}
			final ArrayDeque<Object[]> frames = new ArrayDeque<>();
			frames.push(new Object[] { root, 0 });
			index.put(root, counter);
			low.put(root, counter++);
			stack.push(root);
			onStack.add(root);
			while (!frames.isEmpty()) {
				final Object[] fr = frames.peek();
				@SuppressWarnings("unchecked")
				final List<Long> v = (List<Long>) fr[0];
				final int i = (Integer) fr[1];
				final List<PEdge> vs = out.get(v);
				if (i < vs.size()) {
					fr[1] = i + 1;
					final List<Long> w = vs.get(i).to;
					if (!index.containsKey(w)) {
						index.put(w, counter);
						low.put(w, counter++);
						stack.push(w);
						onStack.add(w);
						frames.push(new Object[] { w, 0 });
					} else if (onStack.contains(w)) {
						low.put(v, Math.min(low.get(v), index.get(w)));
					}
				} else {
					frames.pop();
					if (!frames.isEmpty()) {
						@SuppressWarnings("unchecked")
						final List<Long> u = (List<Long>) frames.peek()[0];
						low.put(u, Math.min(low.get(u), low.get(v)));
					}
					if (low.get(v).equals(index.get(v))) {
						List<Long> w;
						do {
							w = stack.pop();
							onStack.remove(w);
							comp.put(w, compCount);
						} while (!w.equals(v));
						compCount++;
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

	private static List<PEdge> within(final List<PEdge> scc, final List<Long> from, final List<Long> to) {
		final List<PEdge> res = new ArrayList<>();
		if (from.equals(to)) {
			return res;
		}
		final Map<List<Long>, PEdge> parent = new HashMap<>();
		final ArrayDeque<List<Long>> q = new ArrayDeque<>();
		q.add(from);
		parent.put(from, null);
		while (!q.isEmpty() && !parent.containsKey(to)) {
			final List<Long> p = q.poll();
			for (final PEdge e : scc) {
				if (e.from.equals(p) && !parent.containsKey(e.to)) {
					parent.put(e.to, e);
					q.add(e.to);
				}
			}
		}
		for (List<Long> p = to; parent.get(p) != null; p = parent.get(p).from) {
			res.add(0, parent.get(p));
		}
		return res;
	}

	// ---------------------------------------------------------------------
	// \AA: the product of the state graph, the hidden values and the tableau of SpecLiveness /\ ~M.

	private int checkForAll(final Graph g) {
		final Acceptor acc = new Acceptor(QuantifiedFormula.and(specLiveness(), QuantifiedFormula.not(this.matrix)));
		final Set<List<Long>> starts = new LinkedHashSet<>();
		for (final long s0 : g.inits) {
			for (int t = 0; t < this.cands.length; t++) {
				for (final int k : acc.initNodes()) {
					if (stateOk(acc, k, g.states.get(s0), t)) {
						starts.add(Arrays.asList(s0, (long) t, (long) k));
					}
				}
			}
		}
		final Map<List<Long>, List<PEdge>> out = new HashMap<>();
		final List<PEdge> edges = new ArrayList<>();
		final ArrayDeque<List<Long>> q = new ArrayDeque<>(starts);
		final Set<List<Long>> seen = new HashSet<>(starts);
		while (!q.isEmpty()) {
			final List<Long> u = q.poll();
			final long s = u.get(0);
			final int t = u.get(1).intValue(), k = u.get(2).intValue();
			final TLCState st = g.states.get(s);
			final List<PEdge> outs = new ArrayList<>();
			for (final Edge e : g.succ.get(s)) {
				final TLCState st1 = e.to == s ? st.copy() : g.states.get(e.to);
				for (int t1 = 0; t1 < this.cands.length; t1++) {
					if (!stepOk(acc, k, st, t, st1, t1)) {
						continue;
					}
					final long ev = events(acc, k, st, t, st1, t1);
					for (final int k1 : acc.next(k)) {
						if (!stateOk(acc, k1, st1, t1)) {
							continue;
						}
						final List<Long> v = Arrays.asList(e.to, (long) t1, (long) k1);
						final PEdge pe = new PEdge(u, v, e.action, ev);
						outs.add(pe);
						edges.add(pe);
						if (seen.add(v)) {
							q.add(v);
						}
					}
				}
			}
			out.put(u, outs);
		}
		final List<PEdge> lasso = lasso(starts, out, edges, acc.constraints(0));
		if (lasso == null) {
			return EC.NO_ERROR;
		}
		final long first = lasso.isEmpty() ? starts.iterator().next().get(0) : lasso.get(0).from.get(0);
		return printLasso(g, first, lasso.stream().map(e -> e.to.get(0)).collect(Collectors.toList()),
				lasso.stream().map(e -> e.action).collect(Collectors.toList()), this.cycleStart);
	}

	// ---------------------------------------------------------------------
	// Counterexamples.

	private Graph graph;

	private TLCState printState(final TLCState s, final Action a, final TLCState prev, final int num) {
		final TLCStateInfo info = prev == null ? new TLCStateInfo(s)
				: new TLCStateInfo(s, a == null ? Action.UNKNOWN : a);
		info.stateNumber = num;
		StatePrinter.printInvariantViolationStateTraceState(info, prev, num);
		return s;
	}

	/** The step back to an earlier state, labeled by its action even if that state is initial. */
	private static TLCStateInfo backInfo(final TLCState s, final Action a) {
		final Action action = a == null ? Action.UNKNOWN : a;
		final TLCStateInfo info = new TLCStateInfo(s, action);
		info.info = action.getLocation();
		return info;
	}

	/**
	 * Prints the behavior that starts in state first and takes steps to states[i]
	 * by actions[i]; the steps from cycleFrom on repeat forever.
	 */
	private int printLasso(final Graph g, final long first, final List<Long> states, final List<Action> actions,
			final int cycleFrom) {
		MP.printError(EC.TLC_TEMPORAL_PROPERTY_VIOLATED, this.name);
		MP.printError(EC.TLC_COUNTER_EXAMPLE);
		TLCState prev = printState(g.states.get(first), null, null, 1);
		int num = 1, back = 1;
		for (int i = 0; i < states.size(); i++) {
			if (i == cycleFrom) {
				back = num;
			}
			if (i == states.size() - 1 && i >= cycleFrom) {
				break; // the step back to the start of the cycle
			}
			final TLCState s = g.states.get(states.get(i));
			if (s == prev) {
				continue; // the spec stutters
			}
			prev = printState(s, actions.get(i), prev, ++num);
		}
		if (states.isEmpty() || num == back) {
			StatePrinter.printStutteringState(num);
		} else {
			StatePrinter.printBackToState(
					backInfo(g.states.get(states.get(states.size() - 1)), actions.get(actions.size() - 1)), back);
		}
		return EC.TLC_TEMPORAL_PROPERTY_VIOLATED;
	}

	/** Prints the prefix followed by the steps of the cycle, of which the steps from cycleOffset on repeat. */
	private int printExists(final Graph g, final List<PNode> prefix, final List<CNode> cycle, final int cycleOffset) {
		final List<Long> states = new ArrayList<>();
		final List<Action> actions = new ArrayList<>();
		long first = prefix.get(0).state;
		if (this.fromReachable) {
			// The behavior reaching the state from which no witness exists.
			final List<Edge> reach = pathTo(g, first);
			if (!reach.isEmpty()) {
				first = this.pathFrom;
				for (final Edge e : reach) {
					states.add(e.to);
					actions.add(e.action);
				}
			}
		}
		for (int i = 1; i < prefix.size(); i++) {
			states.add(prefix.get(i).state);
			actions.add(prefix.get(i).action);
		}
		final int cycleFrom = states.size() + cycleOffset;
		for (final CNode c : cycle) {
			states.add(c.state);
			actions.add(c.action);
		}
		return printLasso(g, first, states, actions, cycleFrom);
	}

	private long pathFrom;

	/** A shortest path from an initial state to s (empty if s is initial). */
	private List<Edge> pathTo(final Graph g, final long s) {
		final Map<Long, Long> parent = new HashMap<>();
		final Map<Long, Edge> via = new HashMap<>();
		final ArrayDeque<Long> q = new ArrayDeque<>(g.inits);
		for (final long i : g.inits) {
			parent.put(i, null);
		}
		while (!q.isEmpty() && !parent.containsKey(s)) {
			final long u = q.poll();
			for (final Edge e : g.succ.get(u)) {
				if (!parent.containsKey(e.to)) {
					parent.put(e.to, u);
					via.put(e.to, e);
					q.add(e.to);
				}
			}
		}
		final List<Edge> res = new ArrayList<>();
		long cur = s;
		while (parent.get(cur) != null) {
			res.add(0, via.get(cur));
			cur = parent.get(cur);
		}
		this.pathFrom = cur;
		return res;
	}

	// ---------------------------------------------------------------------

	private int check() {
		this.graph = buildGraph();
		if (this.exists) {
			inferDomains(this.graph);
		} else {
			this.domains = new ArrayList<>();
			for (final Set<Value> s : this.closed) {
				this.domains.add(new ArrayList<>(s));
			}
		}
		this.cands = product(this.domains).toArray(new Value[0][]);
		EnabledChoices.set(this.choices);
		try {
			return this.exists ? checkExists(this.graph) : checkForAll(this.graph);
		} finally {
			EnabledChoices.clear();
		}
	}

	/**
	 * @return a checker for each property with temporal quantifiers. Fails if TLC
	 *         cannot check one of them.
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

	/** Warns that only breadth-first model checking checks temporal quantifiers. */
	public static void warnUnchecked(final ITool tool, final String mode) {
		for (final Action property : tool.getSpecProcessor().getTemporalQuantifiers()) {
			MP.printWarning(EC.GENERAL, String.format("%s does not check the property %s (\\EE/\\AA).", mode,
					property.getName()));
		}
	}
}
