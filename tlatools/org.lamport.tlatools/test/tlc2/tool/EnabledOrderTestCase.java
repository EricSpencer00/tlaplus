package tlc2.tool;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import org.junit.Test;

import tlc2.output.EC;
import tlc2.output.EC.ExitStatus;
import tlc2.tool.liveness.ModelCheckerTestCase;

/**
 * ENABLED of fairness conditions whose conjuncts read a primed variable before
 * the conjunct that assigns it, or assign it as e = v'.
 */
public abstract class EnabledOrderTestCase extends ModelCheckerTestCase {

	private final boolean violated;

	protected EnabledOrderTestCase(final String config, final boolean violated) {
		super("EnabledOrder", new String[] { "-config", config + ".cfg" },
				violated ? ExitStatus.VIOLATION_LIVENESS : ExitStatus.SUCCESS);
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
		assertFalse(recorder.recorded(EC.TLC_NESTED_EXPRESSION));
		assertTrue(violated == recorder.recorded(EC.TLC_TEMPORAL_PROPERTY_VIOLATED));
	}
}
