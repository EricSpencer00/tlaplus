package tlc2.tool;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import org.junit.Test;

import tlc2.output.EC;
import tlc2.tool.liveness.ModelCheckerTestCase;

/** SPECIFICATION \EE m : Inner(m): TLC checks Inner with m as a state variable. */
public abstract class HiddenSpecTestCase extends ModelCheckerTestCase {

	private final int violation;

	/** @param violation the error code expected, or EC.NO_ERROR. */
	protected HiddenSpecTestCase(final String config, final int violation, final int exitStatus) {
		super("HiddenSpec", new String[] { "-config", config + ".cfg" }, exitStatus);
		this.violation = violation;
	}

	@Override
	protected boolean noGenerateSpec() {
		return true;
	}

	@Test
	public void testSpec() {
		assertTrue(recorder.recorded(EC.TLC_FINISHED));
		assertFalse(recorder.recorded(EC.GENERAL));
		assertFalse(recorder.recorded(EC.TLC_SPECIFICATION_FEATURES_TEMPORAL_QUANTIFIER));
		if (violation == EC.NO_ERROR) {
			assertTrue(recorder.recordedWithStringValues(EC.TLC_STATS, "13", "12", "0"));
		} else {
			assertTrue(recorder.recorded(violation));
		}
	}
}
