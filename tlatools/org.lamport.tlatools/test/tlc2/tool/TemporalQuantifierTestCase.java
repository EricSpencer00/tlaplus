package tlc2.tool;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import org.junit.Test;

import tlc2.output.EC;
import tlc2.output.EC.ExitStatus;
import tlc2.tool.liveness.ModelCheckerTestCase;

/** Properties \EE x : F and \AA x : F, checked by TemporalQuantifierChecker. */
public abstract class TemporalQuantifierTestCase extends ModelCheckerTestCase {

	private final String violated;
	private final int expectedCode;

	/**
	 * @param violated the property expected to be violated, or null.
	 */
	public TemporalQuantifierTestCase(final String spec, final String config, final String violated) {
		this(spec, config, violated, violated == null ? ExitStatus.SUCCESS : ExitStatus.VIOLATION_LIVENESS,
				EC.NO_ERROR);
	}

	/**
	 * @param expectedCode an error code TLC is expected to report.
	 */
	public TemporalQuantifierTestCase(final String spec, final String config, final String violated,
			final int exitStatus, final int expectedCode) {
		super(spec, new String[] { "-config", config + ".cfg" }, exitStatus);
		this.violated = violated;
		this.expectedCode = expectedCode;
	}

	@Override
	protected boolean noGenerateSpec() {
		return true;
	}

	@Test
	public void testSpec() {
		if (expectedCode != EC.NO_ERROR) {
			assertTrue(recorder.recorded(expectedCode));
			return;
		}
		assertTrue(recorder.recorded(EC.TLC_FINISHED));
		assertFalse(recorder.recorded(EC.GENERAL));
		assertFalse(recorder.recorded(EC.TLC_LIVE_CANNOT_HANDLE_FORMULA));
		if (violated == null) {
			assertFalse(recorder.recorded(EC.TLC_TEMPORAL_PROPERTY_VIOLATED));
		} else {
			assertTrue(recorder.recordedWithStringValue(EC.TLC_TEMPORAL_PROPERTY_VIOLATED, violated));
			assertTrue(recorder.recorded(EC.TLC_COUNTER_EXAMPLE));
		}
	}
}
