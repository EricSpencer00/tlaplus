package tlc2.tool.liveness;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import org.junit.Test;

import tlc2.output.EC;
import tlc2.output.EC.ExitStatus;

/**
 * Temporal properties that TLC used to reject: actions nested in temporal
 * formulas (<><<A>>_v, [](P => [][A]_v), ...) and the while-plus operator -+->.
 */
public abstract class TemporalActionTestCase extends ModelCheckerTestCase {

	private final String violated;

	/**
	 * @param violated the name of the property expected to be violated, or null
	 *                 if all properties hold.
	 */
	public TemporalActionTestCase(final String spec, final String config, final String violated) {
		super(spec, new String[] { "-config", config + ".cfg" },
				violated == null ? ExitStatus.SUCCESS : ExitStatus.VIOLATION_LIVENESS);
		this.violated = violated;
	}

	@Override
	protected boolean noGenerateSpec() {
		return true;
	}

	@Test
	public void testSpec() {
		assertTrue(recorder.recorded(EC.TLC_FINISHED));
		assertFalse(recorder.recorded(EC.GENERAL));
		assertFalse(recorder.recorded(EC.TLC_LIVE_WRONG_FORMULA_FORMAT));
		assertFalse(recorder.recorded(EC.TLC_LIVE_CANNOT_HANDLE_FORMULA));
		if (violated == null) {
			assertFalse(recorder.recorded(EC.TLC_TEMPORAL_PROPERTY_VIOLATED));
		} else {
			assertTrue(recorder.recordedWithStringValue(EC.TLC_TEMPORAL_PROPERTY_VIOLATED, violated));
			assertTrue(recorder.recorded(EC.TLC_COUNTER_EXAMPLE));
		}
	}
}
