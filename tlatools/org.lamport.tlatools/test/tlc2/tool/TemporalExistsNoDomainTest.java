package tlc2.tool;

public class TemporalExistsNoDomainTest extends TemporalExistsTestCase {
	public TemporalExistsNoDomainTest() {
		super("TemporalExists", "TemporalExistsNoDomain", null, tlc2.output.EC.ExitStatus.ERROR, tlc2.output.EC.TLC_LIVE_CANNOT_HANDLE_FORMULA);
	}
}
