package tlc2.tool;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import org.junit.Test;

import tlc2.output.EC;
import tlc2.tool.liveness.ModelCheckerTestCase;

/** Rational state variables under invariants and a liveness property. */
public class RealsHalvingTest extends ModelCheckerTestCase {

	public RealsHalvingTest() {
		super("RealsHalving", new String[] { "-config", "RealsHalving.cfg" });
	}

	@Override
	protected boolean noGenerateSpec() {
		return true;
	}

	@Test
	public void testSpec() {
		assertTrue(recorder.recorded(EC.TLC_FINISHED));
		assertFalse(recorder.recorded(EC.GENERAL));
		assertTrue(recorder.recordedWithStringValues(EC.TLC_STATS, "8", "7", "0"));
	}
}
