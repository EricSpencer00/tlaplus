package tlc2.module;

import tla2sany.semantic.ExprNode;
import tlc2.output.EC;
import tlc2.tool.EvalException;
import tlc2.tool.impl.TLARegistry;
import tlc2.value.ValueConstants;
import tlc2.value.Values;
import tlc2.value.impl.ModelValue;
import tlc2.value.impl.RealValue;
import tlc2.value.impl.UserObj;
import tlc2.value.impl.UserValue;
import tlc2.value.impl.Value;

/**
 * Overrides for the standard module Reals. TLC represents the reals it computes
 * as exact rationals (see {@link RealValue}); +, -, *, ^ and the comparisons
 * of Naturals and Integers accept them. Infinity is not supported.
 */
public class Reals extends UserObj implements ValueConstants {
	public static final long serialVersionUID = 20261204L;

	static {
		TLARegistry.put("RealDivide", "/");
	}

	private static final Value SetReal = new UserValue(new Reals());

	public static Value Real() {
		return SetReal;
	}

	public static Value RealDivide(final Value x, final Value y) {
		final Value d = Naturals.number(y, "second", "/");
		if (RealValue.compare(d, tlc2.value.impl.IntValue.ValZero) == 0) {
			throw new EvalException(EC.TLC_MODULE_DIVISION_BY_ZERO);
		}
		return RealValue.div(Naturals.number(x, "first", "/"), d);
	}

	@Override
	public final int compareTo(final Value val) {
		if (val instanceof UserValue) {
			final UserObj obj = ((UserValue) val).userObj;
			if (obj instanceof Reals) {
				return 0;
			}
			if (obj instanceof Integers || obj instanceof Naturals) {
				return 1;
			}
		}
		if (val instanceof ModelValue) {
			return 1;
		}
		throw new EvalException(EC.TLC_MODULE_COMPARE_VALUE, new String[] { "Real", Values.ppr(val.toString()) });
	}

	@Override
	public final boolean member(final Value val) {
		if (RealValue.isNumber(val)) {
			return true;
		}
		if (val instanceof ModelValue) {
			return ((ModelValue) val).modelValueMember(this);
		}
		throw new EvalException(EC.TLC_MODULE_CHECK_MEMBER_OF, new String[] { Values.ppr(val.toString()), "Real" });
	}

	@Override
	public final boolean isFinite() {
		return false;
	}

	@Override
	public final boolean isEmpty() {
		return false;
	}

	@Override
	public final StringBuffer toString(final StringBuffer sb, final int offset, final boolean swallow) {
		return sb.append("Real");
	}

	@Override
	public String getNonEnumerableErrorMsg(final ExprNode exprNode) {
		return String.format("TLC encountered the non-enumerable quantifier bound\n%1$s\n%2$s\n"
				+ "The set Real contains infinitely many elements. TLC cannot quantify over it, but it handles set "
				+ "membership like T \\subseteq Real for any finite set T.", Values.ppr(this.toString()),
				exprNode.toString());
	}
}
