package tlc2.tool;

/**
 * Next values of variables that are not state variables, namely those bound by
 * \EE and \AA. ENABLED A is true iff some choice of these values, together with
 * some next state, satisfies A. While set, TLC's ENABLED evaluation tries every
 * choice (see Tool#enabled).
 */
public final class EnabledChoices {

	public interface Choices {
		int size();

		/** Makes choice i the next values of the variables. */
		void select(int i);

		/** Ends the evaluation of an ENABLED. */
		void done();
	}

	private static final ThreadLocal<Choices> CURRENT = new ThreadLocal<>();
	private static final ThreadLocal<Boolean> ACTIVE = ThreadLocal.withInitial(() -> false);

	private EnabledChoices() {
	}

	public static void set(final Choices choices) {
		CURRENT.set(choices);
	}

	public static void clear() {
		CURRENT.remove();
	}

	public interface Enabled {
		TLCState get();
	}

	/** Evaluates an ENABLED for every choice, unless one already runs. */
	public static TLCState enabled(final Enabled e) {
		final Choices choices = CURRENT.get();
		if (choices == null || ACTIVE.get()) {
			return e.get();
		}
		ACTIVE.set(true);
		try {
			for (int i = 0; i < choices.size(); i++) {
				choices.select(i);
				final TLCState res = e.get();
				if (res != null) {
					return res;
				}
			}
			return null;
		} finally {
			ACTIVE.set(false);
			choices.done();
		}
	}
}
