package tlc2.tool;

public class TQForAllConstTest extends TemporalQuantifierTestCase {
	public TQForAllConstTest() {
		super("TemporalQuantifiers", "TQForAllConst", null, tlc2.output.EC.ExitStatus.ERROR, tlc2.output.EC.TLC_LIVE_CANNOT_HANDLE_FORMULA);
	}
}
