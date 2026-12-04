package tlc2.tool;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import java.util.ArrayList;
import java.util.List;

import org.junit.Test;

import tlc2.output.EC;
import tlc2.output.EC.ExitStatus;
import tlc2.tool.liveness.ModelCheckerTestCase;

/** An invariant violation whose trace prints rationals as TLA+ expressions. */
public class RealsHalvingViolationTest extends ModelCheckerTestCase {

	public RealsHalvingViolationTest() {
		super("RealsHalving", new String[] { "-config", "RealsHalvingViolation.cfg" },
				ExitStatus.VIOLATION_SAFETY);
	}

	@Override
	protected boolean noGenerateSpec() {
		return true;
	}

	@Test
	public void testSpec() {
		assertTrue(recorder.recorded(EC.TLC_FINISHED));
		assertFalse(recorder.recorded(EC.GENERAL));
		assertTrue(recorder.recordedWithStringValue(EC.TLC_INVARIANT_VIOLATED_BEHAVIOR, "TooSmall"));
		final List<String> trace = new ArrayList<>();
		trace.add("/\\ t = 0\n/\\ x = 1");
		trace.add("/\\ t = 1/2\n/\\ x = 1/2");
		trace.add("/\\ t = 1\n/\\ x = 1/4");
		trace.add("/\\ t = 3/2\n/\\ x = 1/8");
		trace.add("/\\ t = 2\n/\\ x = 1/16");
		trace.add("/\\ t = 5/2\n/\\ x = 1/32");
		trace.add("/\\ t = 3\n/\\ x = 1/64");
		assertTraceWith(recorder.getRecords(EC.TLC_STATE_PRINT2), trace);
	}
}
