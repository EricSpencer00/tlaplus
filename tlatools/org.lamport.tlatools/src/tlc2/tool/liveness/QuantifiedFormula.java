package tlc2.tool.liveness;

import java.util.ArrayList;
import java.util.List;

import tla2sany.semantic.ExprNode;
import tla2sany.semantic.LevelConstants;
import tlc2.tool.ITool;
import tlc2.tool.TLCState;
import tlc2.util.Context;

/**
 * Temporal formulas for {@link tlc2.tool.TemporalQuantifierChecker}: builders
 * for the formula tree of a property with temporal quantifiers, and
 * {@link Acceptor}, which turns a formula into conditions on the steps of a
 * behavior and a tableau.
 */
public final class QuantifiedFormula {

	private QuantifiedFormula() {
	}

	/** A quantifier-free formula, as TLC's liveness checking converts it. */
	public static LiveExprNode of(final ITool tool, final ExprNode expr, final Context con) {
		return Liveness.astToLive(tool, expr, con);
	}

	public static LiveExprNode and(final LiveExprNode a, final LiveExprNode b) {
		return new LNConj(a, b);
	}

	public static LiveExprNode or(final LiveExprNode a, final LiveExprNode b) {
		return new LNDisj(a, b);
	}

	public static LiveExprNode not(final LiveExprNode a) {
		return new LNNeg(a);
	}

	public static LiveExprNode always(final LiveExprNode a) {
		return new LNAll(a);
	}

	public static LiveExprNode eventually(final LiveExprNode a) {
		return new LNEven(a);
	}

	public static LiveExprNode truth() {
		return LNBool.TRUE;
	}

	/**
	 * A formula as conditions on the infinite run of a behavior: conjuncts
	 * []<>X (Büchi), <>[]X (co-Büchi) and <>[]P \/ []<>Q (Streett), with X, P and
	 * Q evaluated on single steps, and a tableau (Manna and Pnueli) for the rest.
	 * A run satisfies the formula iff it passes through tableau nodes consistent
	 * with its states and steps, every promise of the tableau is fulfilled
	 * infinitely often, and the conditions hold on the run's cycle.
	 * <p>
	 * Events of a step, as bits starting at an offset: one bit per promise
	 * (fulfilled by the tableau node at the step's source), then two per
	 * condition (bit 0: the step satisfies X or Q, bit 1: the step violates X or
	 * P).
	 */
	public static final class Acceptor {
		private static final int BUCHI = 0, COBUCHI = 1, STREETT = 2;

		private final TBGraph tableau; // null: no tableau
		private final LNEven[] promises;
		private final List<LiveExprNode[]> conds = new ArrayList<>(); // {X} or {P, Q}
		private final List<Integer> kinds = new ArrayList<>();

		public Acceptor(final LiveExprNode formula) {
			LiveExprNode ln = formula;
			ln.tagExpr(1);
			ln = ln.pushNeg(false).simplify();
			final List<LiveExprNode> rest = new ArrayList<>();
			for (final LiveExprNode c : conjuncts(ln)) {
				if (!classify(c)) {
					rest.add(c);
				}
			}
			if (rest.isEmpty()) {
				this.tableau = null;
				this.promises = new LNEven[0];
			} else {
				LiveExprNode tf = rest.get(0);
				for (int i = 1; i < rest.size(); i++) {
					tf = new LNConj(tf, rest.get(i));
				}
				tf = tf.makeBinary();
				this.tableau = new TBGraph(tf);
				this.promises = tf.extractPromises();
			}
		}

		private static List<LiveExprNode> conjuncts(final LiveExprNode ln) {
			final List<LiveExprNode> res = new ArrayList<>();
			if (ln instanceof LNConj) {
				for (int i = 0; i < ((LNConj) ln).getCount(); i++) {
					res.addAll(conjuncts(((LNConj) ln).getBody(i)));
				}
			} else {
				res.add(ln);
			}
			return res;
		}

		private static boolean isStep(final LiveExprNode ln) {
			return ln.getLevel() <= LevelConstants.ActionLevel && !(ln instanceof LNNext);
		}

		private static LiveExprNode ae(final LiveExprNode ln) {
			if (ln instanceof LNAll && ((LNAll) ln).getBody() instanceof LNEven) {
				final LiveExprNode x = ((LNEven) ((LNAll) ln).getBody()).getBody();
				return isStep(x) ? x : null;
			}
			return null;
		}

		private static LiveExprNode ea(final LiveExprNode ln) {
			if (ln instanceof LNEven && ((LNEven) ln).getBody() instanceof LNAll) {
				final LiveExprNode x = ((LNAll) ((LNEven) ln).getBody()).getBody();
				return isStep(x) ? x : null;
			}
			return null;
		}

		private boolean classify(final LiveExprNode c) {
			LiveExprNode x;
			if ((x = ae(c)) != null) {
				add(BUCHI, x);
				return true;
			}
			if ((x = ea(c)) != null) {
				add(COBUCHI, x);
				return true;
			}
			if (c instanceof LNDisj && ((LNDisj) c).getCount() == 2) {
				final LiveExprNode a = ((LNDisj) c).getBody(0), b = ((LNDisj) c).getBody(1);
				if (ea(a) != null && ae(b) != null) {
					add(STREETT, ea(a), ae(b));
					return true;
				}
				if (ea(b) != null && ae(a) != null) {
					add(STREETT, ea(b), ae(a));
					return true;
				}
			}
			return false;
		}

		private void add(final int kind, final LiveExprNode... xs) {
			this.kinds.add(kind);
			this.conds.add(xs);
		}

		/** @return the number of event bits. */
		public int width() {
			return this.promises.length + 2 * this.conds.size();
		}

		public int nodes() {
			return this.tableau == null ? 1 : this.tableau.size();
		}

		public List<Integer> initNodes() {
			final List<Integer> res = new ArrayList<>();
			if (this.tableau == null) {
				res.add(0);
			} else {
				for (int i = 0; i < this.tableau.getInitCnt(); i++) {
					res.add(this.tableau.getNode(i).getIndex());
				}
			}
			return res;
		}

		public List<Integer> next(final int k) {
			final List<Integer> res = new ArrayList<>();
			if (this.tableau == null) {
				res.add(0);
			} else {
				final TBGraphNode n = get(k);
				for (int i = 0; i < n.nextSize(); i++) {
					res.add(n.nextAt(i).getIndex());
				}
			}
			return res;
		}

		private TBGraphNode get(final int k) {
			return this.tableau.getNode(k);
		}

		/** The state s is consistent with tableau node k. */
		public boolean stateOk(final ITool tool, final int k, final TLCState s) {
			return this.tableau == null || get(k).isConsistent(s, tool);
		}

		/** The step s -> s1 satisfies the action atoms of tableau node k. */
		public boolean stepOk(final ITool tool, final int k, final TLCState s, final TLCState s1) {
			return this.tableau == null || get(k).isConsistent(s, s1, tool);
		}

		/** Events of the step s -> s1 taken from tableau node k. */
		public long events(final ITool tool, final int k, final TLCState s, final TLCState s1, final int offset) {
			long f = 0;
			for (int i = 0; i < this.promises.length; i++) {
				if (get(k).getPar().isFulfilling(this.promises[i])) {
					f |= 1L << (offset + i);
				}
			}
			for (int j = 0; j < this.conds.size(); j++) {
				final int bit = offset + this.promises.length + 2 * j;
				final LiveExprNode[] xs = this.conds.get(j);
				switch (this.kinds.get(j)) {
				case BUCHI:
					if (xs[0].eval(tool, s, s1)) {
						f |= 1L << bit;
					}
					break;
				case COBUCHI:
					if (!xs[0].eval(tool, s, s1)) {
						f |= 1L << (bit + 1);
					}
					break;
				default: // STREETT: <>[]P \/ []<>Q
					if (xs[1].eval(tool, s, s1)) {
						f |= 1L << bit;
					}
					if (!xs[0].eval(tool, s, s1)) {
						f |= 1L << (bit + 1);
					}
					break;
				}
			}
			return f;
		}

		/** @return true iff a cycle whose steps saw the events f is accepting. */
		public boolean accepts(final long f, final int offset) {
			for (int i = 0; i < this.promises.length; i++) {
				if ((f & (1L << (offset + i))) == 0) {
					return false;
				}
			}
			for (int j = 0; j < this.conds.size(); j++) {
				final int bit = offset + this.promises.length + 2 * j;
				final boolean good = (f & (1L << bit)) != 0, bad = (f & (1L << (bit + 1))) != 0;
				switch (this.kinds.get(j)) {
				case BUCHI:
					if (!good) {
						return false;
					}
					break;
				case COBUCHI:
					if (bad) {
						return false;
					}
					break;
				default:
					if (!good && bad) {
						return false;
					}
					break;
				}
			}
			return true;
		}

		/**
		 * For the search of an accepting cycle in a graph: masks of events that the
		 * cycle must see ({mask}), must avoid ({-1, mask}), or, for Streett
		 * conditions, see unless it avoids ({-2, good, bad}).
		 */
		public List<long[]> constraints(final int offset) {
			final List<long[]> res = new ArrayList<>();
			for (int i = 0; i < this.promises.length; i++) {
				res.add(new long[] { 1L << (offset + i) });
			}
			for (int j = 0; j < this.conds.size(); j++) {
				final int bit = offset + this.promises.length + 2 * j;
				switch (this.kinds.get(j)) {
				case BUCHI:
					res.add(new long[] { 1L << bit });
					break;
				case COBUCHI:
					res.add(new long[] { -1, 1L << (bit + 1) });
					break;
				default:
					res.add(new long[] { -2, 1L << bit, 1L << (bit + 1) });
					break;
				}
			}
			return res;
		}
	}
}
