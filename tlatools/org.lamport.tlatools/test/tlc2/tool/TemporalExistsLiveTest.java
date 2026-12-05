package tlc2.tool;

public class TemporalExistsLiveTest extends TemporalExistsTestCase {
	public TemporalExistsLiveTest() {
		super("TemporalExists", "TemporalExistsLive", null, tlc2.output.EC.ExitStatus.ERROR, tlc2.output.EC.TLC_LIVE_CANNOT_HANDLE_FORMULA);
	}
}
