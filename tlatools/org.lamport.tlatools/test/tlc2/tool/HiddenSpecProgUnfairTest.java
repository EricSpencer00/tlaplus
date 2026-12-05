package tlc2.tool;

import tlc2.output.EC;
import tlc2.output.EC.ExitStatus;

public class HiddenSpecProgUnfairTest extends HiddenSpecTestCase {
	public HiddenSpecProgUnfairTest() {
		super("HiddenSpecProgUnfair", EC.TLC_TEMPORAL_PROPERTY_VIOLATED, ExitStatus.VIOLATION_LIVENESS);
	}
}
