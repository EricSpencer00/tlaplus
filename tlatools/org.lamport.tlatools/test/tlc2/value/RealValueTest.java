package tlc2.value;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertTrue;

import java.io.File;
import java.io.IOException;
import java.math.BigDecimal;
import java.math.BigInteger;

import org.junit.Test;

import tlc2.util.FP64;
import tlc2.value.impl.IntValue;
import tlc2.value.impl.RealValue;
import tlc2.value.impl.Value;

public class RealValueTest {

	private static Value r(final long n, final long d) {
		return RealValue.of(BigInteger.valueOf(n), BigInteger.valueOf(d));
	}

	@Test
	public void testNormalForm() {
		assertEquals(r(1, 2), r(-2, -4));
		assertEquals("-1/2", r(1, -2).toString());
		// Integers within the int range are IntValues, with the fingerprints of ints.
		assertTrue(r(6, 3) instanceof IntValue);
		assertEquals(IntValue.gen(2).fingerPrint(FP64.New()), r(6, 3).fingerPrint(FP64.New()));
		assertTrue(RealValue.of(new BigDecimal("2.000")) instanceof IntValue);
		// Integers outside of it are not.
		assertTrue(r(1L << 40, 1) instanceof RealValue);
	}

	@Test
	public void testArithmetic() {
		assertEquals(r(3, 10), RealValue.add(RealValue.of(new BigDecimal("0.1")), RealValue.of(new BigDecimal("0.2"))));
		assertEquals(IntValue.gen(1), RealValue.mul(r(2, 3), r(3, 2)));
		assertEquals(r(9, 4), RealValue.pow(r(2, 3), -2));
		assertTrue(RealValue.compare(r(1, 3), r(1, 2)) < 0);
		assertTrue(r(1, 3).compareTo(IntValue.gen(0)) > 0);
		assertTrue(IntValue.gen(0).compareTo(r(1, 3)) < 0);
	}

	@Test
	public void testSerialization() throws IOException {
		for (final Value v : new Value[] { r(-7, 3), r(1L << 40, 1), r(1, 1L << 62) }) {
			final File f = File.createTempFile("RealValueTest", ".vos");
			f.deleteOnExit();
			final ValueOutputStream out = new ValueOutputStream(f);
			v.write(out);
			out.close();
			final ValueInputStream in = new ValueInputStream(f);
			assertEquals(v, in.read());
			in.close();
		}
	}
}
