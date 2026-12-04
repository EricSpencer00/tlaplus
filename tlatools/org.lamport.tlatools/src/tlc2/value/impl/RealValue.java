package tlc2.value.impl;

import java.io.IOException;
import java.math.BigDecimal;
import java.math.BigInteger;

import tlc2.tool.FingerprintException;
import tlc2.util.FP64;
import tlc2.value.IMVPerm;
import tlc2.value.IValue;
import tlc2.value.IValueInputStream;
import tlc2.value.IValueOutputStream;
import tlc2.value.Values;
import util.Assert;

/**
 * An exact rational number n/d, the values of the standard module Reals that
 * TLC can represent: decimal literals and anything +, -, *, / and ^ (with an
 * integer exponent) compute from them and from integers.
 * <p>
 * Normal form: gcd(n, d) = 1 and d > 0. A value whose denominator is 1 and
 * whose numerator fits in an int is always an {@link IntValue}, never a
 * RealValue, so equality, ordering and fingerprints of integers are those of
 * specs without Reals. Create values with {@link #of(BigInteger, BigInteger)}.
 */
public final class RealValue extends Value {

	private final BigInteger num;
	private final BigInteger den;

	private RealValue(final BigInteger num, final BigInteger den) {
		this.num = num;
		this.den = den;
	}

	/**
	 * @return n/d in normal form, an IntValue if it is an integer within the int
	 *         range.
	 */
	public static Value of(BigInteger n, BigInteger d) {
		if (d.signum() == 0) {
			Assert.fail("Attempted to divide " + n + " by 0.");
		}
		if (d.signum() < 0) {
			n = n.negate();
			d = d.negate();
		}
		final BigInteger g = n.gcd(d);
		if (!g.equals(BigInteger.ONE) && g.signum() != 0) {
			n = n.divide(g);
			d = d.divide(g);
		}
		if (d.equals(BigInteger.ONE) && n.bitLength() < 32) {
			return IntValue.gen(n.intValue());
		}
		return new RealValue(n, d);
	}

	public static Value of(final BigDecimal dec) {
		if (dec.scale() <= 0) {
			return of(dec.toBigIntegerExact(), BigInteger.ONE);
		}
		return of(dec.unscaledValue(), BigInteger.TEN.pow(dec.scale()));
	}

	/**
	 * @return true iff v is an IntValue or a RealValue.
	 */
	public static boolean isNumber(final Value v) {
		return v instanceof IntValue || v instanceof RealValue;
	}

	private static BigInteger num(final Value v) {
		return v instanceof RealValue ? ((RealValue) v).num : BigInteger.valueOf(((IntValue) v).val);
	}

	private static BigInteger den(final Value v) {
		return v instanceof RealValue ? ((RealValue) v).den : BigInteger.ONE;
	}

	// Arithmetic on IntValues and RealValues. Callers check isNumber first.

	public static Value add(final Value x, final Value y) {
		return of(num(x).multiply(den(y)).add(num(y).multiply(den(x))), den(x).multiply(den(y)));
	}

	public static Value sub(final Value x, final Value y) {
		return of(num(x).multiply(den(y)).subtract(num(y).multiply(den(x))), den(x).multiply(den(y)));
	}

	public static Value mul(final Value x, final Value y) {
		return of(num(x).multiply(num(y)), den(x).multiply(den(y)));
	}

	public static Value div(final Value x, final Value y) {
		return of(num(x).multiply(den(y)), den(x).multiply(num(y)));
	}

	public static Value neg(final Value x) {
		return of(num(x).negate(), den(x));
	}

	public static Value pow(final Value x, final int e) {
		if (e >= 0) {
			return of(num(x).pow(e), den(x).pow(e));
		}
		return of(den(x).pow(-e), num(x).pow(-e));
	}

	public static int compare(final Value x, final Value y) {
		return num(x).multiply(den(y)).compareTo(num(y).multiply(den(x)));
	}

	/**
	 * @return true iff this value is an integer (outside the int range).
	 */
	public boolean isInteger() {
		return this.den.equals(BigInteger.ONE);
	}

	@Override
	public byte getKind() {
		return REALVALUE;
	}

	@Override
	public int compareTo(final Object obj) {
		try {
			if (obj instanceof RealValue || obj instanceof IntValue) {
				return compare(this, (Value) obj);
			}
			if (!(obj instanceof ModelValue)) {
				Assert.fail("Attempted to compare the real number " + Values.ppr(this.toString())
						+ " with the non-number:\n" + Values.ppr(obj.toString()), getSource());
			}
			return ((ModelValue) obj).modelValueCompareTo(this);
		} catch (RuntimeException | OutOfMemoryError e) {
			if (hasSource()) {
				throw FingerprintException.getNewHead(this, e);
			} else {
				throw e;
			}
		}
	}

	@Override
	public boolean equals(final Object obj) {
		try {
			if (obj instanceof RealValue) {
				final RealValue r = (RealValue) obj;
				return this.num.equals(r.num) && this.den.equals(r.den);
			}
			if (obj instanceof IntValue) {
				return false; // Normal form.
			}
			if (!(obj instanceof ModelValue)) {
				Assert.fail("Attempted to check equality of the real number " + Values.ppr(this.toString())
						+ " with the non-number:\n" + Values.ppr(obj.toString()), getSource());
			}
			return ((ModelValue) obj).modelValueEquals(this);
		} catch (RuntimeException | OutOfMemoryError e) {
			if (hasSource()) {
				throw FingerprintException.getNewHead(this, e);
			} else {
				throw e;
			}
		}
	}

	@Override
	public boolean member(final Value elem) {
		Assert.fail("Attempted to check if the value:\n" + Values.ppr(elem.toString())
				+ "\nis an element of the real number " + Values.ppr(this.toString()), getSource());
		return false;
	}

	@Override
	public boolean isFinite() {
		Assert.fail("Attempted to check if the real number " + Values.ppr(this.toString()) + " is a finite set.",
				getSource());
		return false;
	}

	@Override
	public Value takeExcept(final ValueExcept ex) {
		if (ex.idx < ex.path.length) {
			Assert.fail("Attempted to apply EXCEPT construct to the real number " + Values.ppr(this.toString()) + ".",
					getSource());
		}
		return ex.value;
	}

	@Override
	public Value takeExcept(final ValueExcept[] exs) {
		if (exs.length != 0) {
			Assert.fail("Attempted to apply EXCEPT construct to the real number " + Values.ppr(this.toString()) + ".",
					getSource());
		}
		return this;
	}

	@Override
	public int size() {
		Assert.fail("Attempted to compute the number of elements in the real number " + Values.ppr(this.toString())
				+ ".", getSource());
		return 0;
	}

	@Override
	public boolean mutates() {
		return false;
	}

	@Override
	public boolean isNormalized() {
		return true;
	}

	@Override
	public Value normalize() {
		return this;
	}

	@Override
	public boolean isDefined() {
		return true;
	}

	@Override
	public IValue deepCopy() {
		return this;
	}

	@Override
	public IValue permute(final IMVPerm perm) {
		return this;
	}

	@Override
	public void write(final IValueOutputStream vos) throws IOException {
		vos.writeByte(REALVALUE);
		writeBig(vos, this.num);
		writeBig(vos, this.den);
	}

	private static void writeBig(final IValueOutputStream vos, final BigInteger b) throws IOException {
		final byte[] bytes = b.toByteArray();
		vos.writeInt(bytes.length);
		for (final byte x : bytes) {
			vos.writeByte(x);
		}
	}

	public static Value read(final IValueInputStream vis) throws IOException {
		final BigInteger n = readBig(vis);
		return of(n, readBig(vis));
	}

	private static BigInteger readBig(final IValueInputStream vis) throws IOException {
		final byte[] bytes = new byte[vis.readInt()];
		for (int i = 0; i < bytes.length; i++) {
			bytes[i] = vis.readByte();
		}
		return new BigInteger(bytes);
	}

	@Override
	public long fingerPrint(final long fp) {
		return FP64.Extend(FP64.Extend(FP64.Extend(fp, REALVALUE), this.num.toString()), this.den.toString());
	}

	/* Prints n/d, or n for an integer, both TLA+ expressions of this value. */
	@Override
	public StringBuffer toString(final StringBuffer sb, final int offset, final boolean ignored) {
		sb.append(this.num);
		if (!isInteger()) {
			sb.append('/').append(this.den);
		}
		return sb;
	}
}
