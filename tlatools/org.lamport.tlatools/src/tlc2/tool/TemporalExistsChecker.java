package tlc2.tool;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import tla2sany.semantic.ASTConstants;
import tla2sany.semantic.ExprNode;
import tla2sany.semantic.FormalParamNode;
import tla2sany.semantic.OpApplNode;
import tla2sany.semantic.OpDefNode;
import tla2sany.semantic.SymbolNode;
import tlc2.output.EC;
import tlc2.output.MP;
import tlc2.output.StatePrinter;
import tlc2.util.Context;
import tlc2.util.FP64;
import tlc2.value.IBoolValue;
import tlc2.value.impl.Enumerable;
import tlc2.value.impl.LazyValue;
import tlc2.value.impl.SetEnumValue;
import tlc2.value.impl.TupleValue;
import tlc2.value.impl.Value;
import tlc2.value.impl.ValueEnumeration;
import tlc2.value.impl.ValueVec;
import util.Assert;

/**
 * Checks properties \EE x1, ..., xn : F, where F is a safety formula
 * IF /\ [][A1]_v1 /\ ... /\ [][Ak]_vk /\ []P1 /\ ... with state predicates IF
 * and Pi, and where IF contains a conjunct xi \in Si with a finite set Si for
 * every xi.
 * <p>
 * For a finite prefix of a behavior, W is the set of values of <<x1, ..., xn>>
 * that some sequence of witness values satisfying F on the prefix ends in. A
 * behavior satisfies \EE x : F iff W is never empty: F is a safety property and
 * the domain is finite (König's lemma). Because \EE is insensitive to stuttering,
 * W is closed under steps in which only the xi change. W depends on the path,
 * not just the state, so this checker explores pairs <<state, W>>.
 * <p>
 * During evaluation, each xi is bound to a {@link Binding}, which
 * {@link tlc2.tool.impl.Spec#lookup} resolves to the value of xi in the state
 * being read.
 */
public final class TemporalExistsChecker {

	/**
	 * The value of a hidden variable: next in the state nextState, cur in every
	 * other.
	 */
	public static final class Binding {
		private Value cur;
		private Value next;
		private TLCState nextState;

		public Value in(final TLCState s) {
			return s != null && s == this.nextState ? this.next : this.cur;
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
	private final Binding[] bindings;
	private final Value[][] domains;
	private final List<Formula> inits = new ArrayList<>();
	private final List<Formula> steps = new ArrayList<>();
	private final List<Formula> always = new ArrayList<>();
	private final List<TupleValue> candidates = new ArrayList<>();

	private TemporalExistsChecker(final ITool tool, final Action property) {
		this.tool = tool;
		this.name = property.getName().toString();
		final OpApplNode te = (OpApplNode) property.pred;
		final FormalParamNode[] xs = te.getUnbdedQuantSymbols();
		this.bindings = new Binding[xs.length];
		this.domains = new Value[xs.length][];
		Context c = property.con;
		for (int i = 0; i < xs.length; i++) {
			this.bindings[i] = new Binding();
			c = c.cons(xs[i], this.bindings[i]);
		}
		split((ExprNode) te.getArgs()[0], c, te);
		for (int i = 0; i < xs.length; i++) {
			if (this.domains[i] == null) {
				Assert.fail(EC.TLC_LIVE_CANNOT_HANDLE_FORMULA, String.format(
						"%s\nTLC checks \\EE only if the initial predicate of its body contains a conjunct "
								+ "%s \\in S for a finite set S.",
						te, xs[i].getName()));
			}
		}
		enumerate(0, new Value[xs.length]);
	}

	private void enumerate(final int i, final Value[] tuple) {
		if (i == tuple.length) {
			this.candidates.add(new TupleValue(tuple.clone()));
			return;
		}
		for (final Value v : this.domains[i]) {
			tuple[i] = v;
			enumerate(i + 1, tuple);
		}
	}

	/**
	 * Splits the body of \EE into its initial predicates, [][A]_v conjuncts and
	 * []P conjuncts, and finds the domains of the hidden variables.
	 */
	private void split(final ExprNode expr, final Context c, final OpApplNode te) {
		if (expr instanceof OpApplNode) {
			final OpApplNode appl = (OpApplNode) expr;
			final SymbolNode op = appl.getOperator();
			final int opcode = BuiltInOPs.getOpCode(op.getName());
			if (opcode == 0 && op.getKind() == ASTConstants.UserDefinedOpKind) {
				final OpDefNode odn = (OpDefNode) op;
				if (odn.getBody() != null && !odn.getInRecursive()
						&& (this.tool.getLevelBound(expr, c, this.tool.getId()) > 1 || isSplittable(odn.getBody()))) {
					split(odn.getBody(), this.tool.getOpContext(odn, appl.getArgs(), c, false), te);
					return;
				}
			}
			if (opcode == ToolGlobals.OPCODE_cl || opcode == ToolGlobals.OPCODE_land) {
				for (final Object arg : appl.getArgs()) {
					split((ExprNode) arg, c, te);
				}
				return;
			}
			if (opcode == ToolGlobals.OPCODE_nop) {
				split((ExprNode) appl.getArgs()[0], c, te);
				return;
			}
			if (opcode == ToolGlobals.OPCODE_box) {
				final ExprNode arg = (ExprNode) appl.getArgs()[0];
				if (arg instanceof OpApplNode && BuiltInOPs
						.getOpCode(((OpApplNode) arg).getOperator().getName()) == ToolGlobals.OPCODE_sa) {
					this.steps.add(new Formula(arg, c));
					return;
				}
				if (this.tool.getLevelBound(arg, c, this.tool.getId()) <= 1) {
					this.always.add(new Formula(arg, c));
					return;
				}
			}
			if (opcode == ToolGlobals.OPCODE_in) {
				final int i = boundIndex((ExprNode) appl.getArgs()[0], c);
				if (i >= 0 && this.domains[i] == null) {
					final Value set = (Value) this.tool.eval((ExprNode) appl.getArgs()[1], c, TLCState.Empty);
					if (set instanceof Enumerable && set.isFinite()) {
						final SetEnumValue elems = (SetEnumValue) set.toSetEnum();
						final ValueVec vv = elems.elems;
						this.domains[i] = new Value[vv.size()];
						for (int j = 0; j < vv.size(); j++) {
							this.domains[i][j] = vv.elementAt(j);
						}
					}
				}
			}
		}
		if (this.tool.getLevelBound(expr, c, this.tool.getId()) > 1) {
			Assert.fail(EC.TLC_LIVE_CANNOT_HANDLE_FORMULA, String.format(
					"%s\nTLC checks \\EE only if its body is a conjunction of state predicates, [][A]_v and "
							+ "[]P formulas, but it contains:\n%s",
					te, expr));
		}
		this.inits.add(new Formula(expr, c));
	}

	private static boolean isSplittable(final ExprNode body) {
		if (!(body instanceof OpApplNode)) {
			return false;
		}
		final int opcode = BuiltInOPs.getOpCode(((OpApplNode) body).getOperator().getName());
		return opcode == ToolGlobals.OPCODE_cl || opcode == ToolGlobals.OPCODE_land || opcode == ToolGlobals.OPCODE_in;
	}

	/**
	 * @return i if expr denotes the i-th hidden variable, possibly through
	 *         operator parameters, and -1 otherwise.
	 */
	private int boundIndex(final ExprNode expr, final Context c) {
		if (!(expr instanceof OpApplNode) || ((OpApplNode) expr).getArgs().length != 0) {
			return -1;
		}
		final Object val = c.lookup(((OpApplNode) expr).getOperator());
		for (int i = 0; i < this.bindings.length; i++) {
			if (val == this.bindings[i]) {
				return i;
			}
		}
		if (val instanceof LazyValue && ((LazyValue) val).expr instanceof ExprNode) {
			return boundIndex((ExprNode) ((LazyValue) val).expr, ((LazyValue) val).con);
		}
		return -1;
	}

	private void bind(final TupleValue cur, final TupleValue next, final TLCState nextState) {
		for (int i = 0; i < this.bindings.length; i++) {
			this.bindings[i].cur = cur.elems[i];
			this.bindings[i].next = next == null ? null : next.elems[i];
			this.bindings[i].nextState = nextState;
		}
	}

	private boolean holds(final Formula f, final TLCState s0, final TLCState s1) {
		final Object val = this.tool.eval(f.expr, f.con, s0, s1, EvalControl.Clear);
		if (!(val instanceof IBoolValue)) {
			Assert.fail(EC.TLC_EXPECTED_VALUE, new String[] { "boolean", f.expr.toString() });
		}
		return ((IBoolValue) val).getVal();
	}

	private boolean holdsInState(final TLCState s, final TupleValue t, final List<Formula> preds) {
		bind(t, null, null);
		for (final Formula f : preds) {
			if (!holds(f, s, TLCState.Empty)) {
				return false;
			}
		}
		return true;
	}

	private boolean holdsOnStep(final TLCState s, final TupleValue t, final TLCState s1, final TupleValue t1) {
		if (!holdsInState(s1, t1, this.always)) {
			return false;
		}
		bind(t, t1, s1);
		for (final Formula f : this.steps) {
			if (!holds(f, s, s1)) {
				return false;
			}
		}
		return true;
	}

	/** @return the witnesses after the step s -> s1, closed under stuttering. */
	private Set<TupleValue> successors(final TLCState s, final Set<TupleValue> w, final TLCState s1) {
		final Set<TupleValue> res = new LinkedHashSet<>();
		for (final TupleValue t1 : this.candidates) {
			for (final TupleValue t : w) {
				if (holdsOnStep(s, t, s1, t1)) {
					res.add(t1);
					break;
				}
			}
		}
		return close(s1, res);
	}

	/** Adds the witnesses that steps changing only the hidden variables reach. */
	private Set<TupleValue> close(final TLCState s, final Set<TupleValue> w) {
		// A distinct object, so that Binding#in can tell s from its successor.
		final TLCState copy = s.copy();
		final ArrayDeque<TupleValue> todo = new ArrayDeque<>(w);
		while (!todo.isEmpty()) {
			final TupleValue t = todo.poll();
			for (final TupleValue t1 : this.candidates) {
				if (!w.contains(t1) && holdsOnStep(s, t, copy, t1)) {
					w.add(t1);
					todo.add(t1);
				}
			}
		}
		return w;
	}

	private static long fingerprint(final TLCState s, final Set<TupleValue> w) {
		final SetEnumValue set = new SetEnumValue(w.toArray(new Value[0]), false);
		set.normalize();
		return set.fingerPrint(FP64.Extend(FP64.New(), s.fingerPrint()));
	}

	private static final class Node {
		final TLCState state;
		final Action action;
		final Node parent;
		final Set<TupleValue> witnesses;

		Node(final TLCState state, final Action action, final Node parent, final Set<TupleValue> witnesses) {
			this.state = state;
			this.action = action;
			this.parent = parent;
			this.witnesses = witnesses;
		}
	}

	/** @return the error code of the violation, or EC.NO_ERROR. */
	private int check() {
		final Map<Long, Node> seen = new HashMap<>();
		final ArrayDeque<Node> queue = new ArrayDeque<>();
		final StateVec inits = this.tool.getInitStates();
		for (int i = 0; i < inits.size(); i++) {
			final TLCState s0 = inits.elementAt(i);
			if (!this.tool.isInModel(s0)) {
				continue;
			}
			final Set<TupleValue> w = new LinkedHashSet<>();
			for (final TupleValue t : this.candidates) {
				if (holdsInState(s0, t, this.inits) && holdsInState(s0, t, this.always)) {
					w.add(t);
				}
			}
			final Node n = new Node(s0, null, null, close(s0, w));
			if (n.witnesses.isEmpty()) {
				return violation(n);
			}
			if (seen.putIfAbsent(fingerprint(s0, n.witnesses), n) == null) {
				queue.add(n);
			}
		}
		final Action[] actions = this.tool.getActions();
		while (!queue.isEmpty()) {
			final Node n = queue.poll();
			for (final Action a : actions) {
				final StateVec nexts = this.tool.getNextStates(a, n.state);
				for (int i = 0; i < nexts.size(); i++) {
					final TLCState s1 = nexts.elementAt(i);
					if (!this.tool.isInModel(s1) || !this.tool.isInActions(n.state, s1)) {
						continue;
					}
					final Node n1 = new Node(s1, a, n, successors(n.state, n.witnesses, s1));
					if (n1.witnesses.isEmpty()) {
						return violation(n1);
					}
					if (seen.putIfAbsent(fingerprint(s1, n1.witnesses), n1) == null) {
						queue.add(n1);
					}
				}
			}
		}
		return EC.NO_ERROR;
	}

	private int violation(final Node last) {
		final List<Node> trace = new ArrayList<>();
		for (Node n = last; n != null; n = n.parent) {
			trace.add(0, n);
		}
		MP.printError(EC.TLC_TEMPORAL_PROPERTY_VIOLATED, this.name);
		MP.printError(EC.TLC_COUNTER_EXAMPLE);
		TLCState prev = null;
		for (int i = 0; i < trace.size(); i++) {
			final Node n = trace.get(i);
			final TLCStateInfo info = n.action == null ? new TLCStateInfo(n.state) : new TLCStateInfo(n.state, n.action);
			info.stateNumber = i + 1;
			StatePrinter.printInvariantViolationStateTraceState(info, prev, i + 1);
			prev = n.state;
		}
		return EC.TLC_TEMPORAL_PROPERTY_VIOLATED;
	}

	/**
	 * @return a checker for each property \EE x : F of the model. Fails if TLC
	 *         cannot check one of them.
	 */
	public static List<TemporalExistsChecker> create(final ITool tool) {
		final List<TemporalExistsChecker> res = new ArrayList<>();
		for (final Action property : tool.getSpecProcessor().getTemporalExists()) {
			res.add(new TemporalExistsChecker(tool, property));
		}
		return res;
	}

	/**
	 * @return the error code of the first violation, or EC.NO_ERROR.
	 */
	public static int check(final List<TemporalExistsChecker> checkers) {
		for (final TemporalExistsChecker checker : checkers) {
			final int res = checker.check();
			if (res != EC.NO_ERROR) {
				return res;
			}
		}
		return EC.NO_ERROR;
	}

	/**
	 * Warns that the model has properties \EE x : F, which only breadth-first
	 * model checking checks.
	 */
	public static void warnUnchecked(final ITool tool, final String mode) {
		for (final Action property : tool.getSpecProcessor().getTemporalExists()) {
			MP.printWarning(EC.GENERAL, String.format("%s does not check the property %s (\\EE).", mode,
					property.getName()));
		}
	}
}
