package tlc2.tool.liveness;

import java.util.List;

import tla2sany.semantic.LevelConstants;
import tlc2.output.EC;
import tlc2.tool.ITool;
import tlc2.tool.TLCState;
import util.Assert;

/**
 * Weak until: p W q holds iff p holds until q holds, or p holds forever. TLA+ has
 * no until operator; TLC uses this node to check the while-plus operator -+->
 * (see Liveness#astToLive).
 * <p>
 * In the particle tableau, p W q is a beta-formula that expands into q and
 * p /\ ()(p W q). It is no promise. Its negation is the strong until
 * ~q U (~p /\ ~q), written (~q W (~p /\ ~q)) /\ <>(~p /\ ~q), whose
 * <>-conjunct is the promise.
 */
class LNWeakUntil extends LiveExprNode {
	private static final String UNTIL = " W ";
	private final LiveExprNode p;
	private final LiveExprNode q;

	public LNWeakUntil(final LiveExprNode p, final LiveExprNode q) {
		this.p = p;
		this.q = q;
	}

	public final LiveExprNode getLeft() {
		return this.p;
	}

	public final LiveExprNode getRight() {
		return this.q;
	}

	/**
	 * @return p /\ ()(p W q), the second disjunct of the expansion of p W q.
	 */
	final LiveExprNode getStep() {
		return new LNConj(this.p, new LNNext(this));
	}

	public final int getLevel() {
		return LevelConstants.TemporalLevel;
	}

	public final boolean containAction() {
		return this.p.containAction() || this.q.containAction();
	}

	@Override
	public final boolean isPositiveForm() {
		return this.p.isPositiveForm() && this.q.isPositiveForm();
	}

	public final boolean eval(ITool tool, TLCState s1, TLCState s2) {
		Assert.fail(EC.TLC_LIVE_CANNOT_EVAL_FORMULA, UNTIL);
		return false; // make compiler happy
	}

	@Override
	public boolean evalOnLasso(ITool tool, List<TLCState> states, int cyclePos, int pos) {
		// Walk the lasso from pos. Once a position repeats, p has held on every
		// position of the cycle without q, i.e. p holds forever.
		final int len = states.size();
		int i = pos;
		for (int steps = 0; steps <= len; steps++) {
			if (q.evalOnLasso(tool, states, cyclePos, i)) {
				return true;
			}
			if (!p.evalOnLasso(tool, states, cyclePos, i)) {
				return false;
			}
			i = (i + 1 < len) ? i + 1 : cyclePos;
		}
		return true;
	}

	public final void toString(StringBuffer sb, String padding) {
		sb.append("(");
		this.p.toString(sb, padding + " ");
		sb.append(UNTIL);
		this.q.toString(sb, padding + " ");
		sb.append(")");
	}

	public void extractPromises(TBPar promises) {
		this.p.extractPromises(promises);
		this.q.extractPromises(promises);
	}

	public int tagExpr(int tag) {
		return this.q.tagExpr(this.p.tagExpr(tag));
	}

	public final LiveExprNode makeBinary() {
		return new LNWeakUntil(this.p.makeBinary(), this.q.makeBinary());
	}

	public LiveExprNode flattenSingleJunctions() {
		return new LNWeakUntil(this.p.flattenSingleJunctions(), this.q.flattenSingleJunctions());
	}

	public LiveExprNode simplify() {
		return new LNWeakUntil(this.p.simplify(), this.q.simplify());
	}

	public LiveExprNode pushNeg() {
		return negate(this.p.pushNeg(), this.q.pushNeg());
	}

	public LiveExprNode pushNeg(boolean hasNeg) {
		if (hasNeg) {
			return negate(this.p.pushNeg(true), this.q.pushNeg(true));
		}
		return new LNWeakUntil(this.p.pushNeg(false), this.q.pushNeg(false));
	}

	// ~(p W q) == (~q W (~p /\ ~q)) /\ <>(~p /\ ~q)
	private static LiveExprNode negate(final LiveExprNode notP, final LiveExprNode notQ) {
		final LiveExprNode stop = new LNConj(notP, notQ);
		return new LNConj(new LNWeakUntil(notQ, stop), new LNEven(stop));
	}

	public boolean equals(LiveExprNode exp) {
		if (exp instanceof LNWeakUntil) {
			final LNWeakUntil other = (LNWeakUntil) exp;
			return this.p.equals(other.p) && this.q.equals(other.q);
		}
		return false;
	}

	public String toDotViz() {
		return "(" + this.p.toDotViz() + UNTIL + this.q.toDotViz() + ")";
	}
}
