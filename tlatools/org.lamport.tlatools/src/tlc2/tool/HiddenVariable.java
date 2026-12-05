package tlc2.tool;

import tla2sany.semantic.OpDeclNode;

/**
 * A variable bound by \EE in the specification (SPECIFICATION \EE x : S): TLC
 * checks S with x as an additional state variable, which is sound for
 * properties that do not mention x, and binds x to this marker. Lookups resolve
 * it to the state's value, and assignments x' = e and UNCHANGED x to the
 * declaration.
 */
public final class HiddenVariable {
	public final OpDeclNode decl;

	public HiddenVariable(final OpDeclNode decl) {
		this.decl = decl;
	}
}
