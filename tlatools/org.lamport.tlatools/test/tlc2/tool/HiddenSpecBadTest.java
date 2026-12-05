package tlc2.tool;

import tlc2.output.EC;
import tlc2.output.EC.ExitStatus;

public class HiddenSpecBadTest extends HiddenSpecTestCase {
	public HiddenSpecBadTest() {
		super("HiddenSpecBad", EC.TLC_INVARIANT_VIOLATED_BEHAVIOR, ExitStatus.VIOLATION_SAFETY);
	}
}
