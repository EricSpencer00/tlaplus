package tlc2.tool.impl;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import tla2sany.semantic.ASTConstants;
import tla2sany.semantic.ExprOrOpArgNode;
import tla2sany.semantic.LetInNode;
import tla2sany.semantic.OpApplNode;
import tla2sany.semantic.OpDefNode;
import tla2sany.semantic.SemanticNode;
import tla2sany.semantic.SymbolNode;
import tlc2.tool.BuiltInOPs;
import tlc2.tool.ToolGlobals;

/**
 * Orders the conjuncts of a conjunction for computing ENABLED so that a
 * conjunct that assigns v' (v' = e, v' \in S, UNCHANGED v) precedes conjuncts
 * that read v'. TLC computes ENABLED by assigning primed variables in the order
 * of the conjuncts, so A == y' = x' + 1 /\ x' = 0 used to fail. Conjunction is
 * commutative; the order only decides whether TLC can evaluate it. Conjuncts
 * keep their order unless a dependency requires otherwise.
 */
final class EnabledOrder {

	private static final Map<OpApplNode, ExprOrOpArgNode[]> CACHE = Collections
			.synchronizedMap(new IdentityHashMap<>());

	private EnabledOrder() {
	}

	static ExprOrOpArgNode[] order(final OpApplNode conj, final ExprOrOpArgNode[] args) {
		return CACHE.computeIfAbsent(conj, k -> compute(args));
	}

	private static ExprOrOpArgNode[] compute(final ExprOrOpArgNode[] args) {
		final int n = args.length;
		final List<Set<SymbolNode>> assigns = new ArrayList<>(), reads = new ArrayList<>();
		for (final ExprOrOpArgNode a : args) {
			final Set<SymbolNode> as = assigned(a, 0);
			final Set<SymbolNode> rs = new HashSet<>();
			primed(a, false, rs, Collections.newSetFromMap(new IdentityHashMap<>()));
			rs.removeAll(as);
			assigns.add(as);
			reads.add(rs);
		}
		final Set<SymbolNode> all = new HashSet<>();
		for (final Set<SymbolNode> as : assigns) {
			all.addAll(as);
		}
		final ExprOrOpArgNode[] res = new ExprOrOpArgNode[n];
		final boolean[] used = new boolean[n];
		final Set<SymbolNode> done = new HashSet<>();
		for (int r = 0; r < n; r++) {
			int pick = -1;
			for (int i = 0; i < n && pick < 0; i++) {
				if (!used[i] && ready(reads.get(i), done, all)) {
					pick = i;
				}
			}
			if (pick < 0) {
				for (int i = 0; i < n && pick < 0; i++) {
					if (!used[i]) {
						pick = i;
					}
				}
			}
			used[pick] = true;
			res[r] = args[pick];
			done.addAll(assigns.get(pick));
		}
		return res;
	}

	/** Every read variable that some conjunct assigns has been assigned. */
	private static boolean ready(final Set<SymbolNode> reads, final Set<SymbolNode> done, final Set<SymbolNode> all) {
		for (final SymbolNode v : reads) {
			if (all.contains(v) && !done.contains(v)) {
				return false;
			}
		}
		return true;
	}

	private static int opcode(final SemanticNode e) {
		return e instanceof OpApplNode ? BuiltInOPs.getOpCode(((OpApplNode) e).getOperator().getName()) : -1;
	}

	private static SymbolNode var(final SemanticNode e) {
		if (e instanceof OpApplNode && ((OpApplNode) e).getArgs().length == 0
				&& ((OpApplNode) e).getOperator().getKind() == ASTConstants.VariableDeclKind) {
			return ((OpApplNode) e).getOperator();
		}
		return null;
	}

	private static OpDefNode definition(final SemanticNode e) {
		if (e instanceof OpApplNode && opcode(e) == 0
				&& ((OpApplNode) e).getOperator().getKind() == ASTConstants.UserDefinedOpKind) {
			final OpDefNode odn = (OpDefNode) ((OpApplNode) e).getOperator();
			return odn.getBody() != null && !odn.getInRecursive() ? odn : null;
		}
		return null;
	}

	/** State variables v that every way of satisfying e assigns as v'. */
	private static Set<SymbolNode> assigned(final SemanticNode e, final int depth) {
		final Set<SymbolNode> res = new HashSet<>();
		if (depth > 32) {
			return res;
		}
		final OpDefNode odn = definition(e);
		if (odn != null) {
			return assigned(odn.getBody(), depth + 1);
		}
		final int opcode = opcode(e);
		switch (opcode) {
		case ToolGlobals.OPCODE_eq:
		case ToolGlobals.OPCODE_in: {
			final ExprOrOpArgNode lhs = ((OpApplNode) e).getArgs()[0];
			if (opcode(lhs) == ToolGlobals.OPCODE_prime) {
				final SymbolNode v = var(((OpApplNode) lhs).getArgs()[0]);
				if (v != null) {
					res.add(v);
				}
			}
			if (opcode == ToolGlobals.OPCODE_eq) {
				final ExprOrOpArgNode rhs = ((OpApplNode) e).getArgs()[1];
				if (opcode(rhs) == ToolGlobals.OPCODE_prime) {
					final SymbolNode v = var(((OpApplNode) rhs).getArgs()[0]);
					if (v != null) {
						res.add(v);
					}
				}
			}
			return res;
		}
		case ToolGlobals.OPCODE_unchanged:
			primed(((OpApplNode) e).getArgs()[0], true, res, Collections.newSetFromMap(new IdentityHashMap<>()));
			return res;
		case ToolGlobals.OPCODE_cl:
		case ToolGlobals.OPCODE_land:
			for (final ExprOrOpArgNode a : ((OpApplNode) e).getArgs()) {
				res.addAll(assigned(a, depth + 1));
			}
			return res;
		case ToolGlobals.OPCODE_dl:
		case ToolGlobals.OPCODE_lor: {
			Set<SymbolNode> inter = null;
			for (final ExprOrOpArgNode a : ((OpApplNode) e).getArgs()) {
				final Set<SymbolNode> as = assigned(a, depth + 1);
				if (inter == null) {
					inter = as;
				} else {
					inter.retainAll(as);
				}
			}
			return inter == null ? res : inter;
		}
		case ToolGlobals.OPCODE_be: // \E x \in S : P
			return assigned(((OpApplNode) e).getArgs()[0], depth + 1);
		case ToolGlobals.OPCODE_nop:
			return assigned(((OpApplNode) e).getArgs()[0], depth + 1);
		default:
			return res;
		}
	}

	/**
	 * Adds the state variables that occur primed in e (all of them if inPrime,
	 * e.g. in <<x, y>>' or UNCHANGED).
	 */
	private static void primed(final SemanticNode e, final boolean inPrime, final Set<SymbolNode> res,
			final Set<SemanticNode> seen) {
		if (e == null || !seen.add(e)) {
			return;
		}
		if (inPrime) {
			final SymbolNode v = var(e);
			if (v != null) {
				res.add(v);
				return;
			}
		}
		if (e instanceof LetInNode) {
			primed(((LetInNode) e).getBody(), inPrime, res, seen);
			return;
		}
		if (!(e instanceof OpApplNode)) {
			return;
		}
		final boolean prime = inPrime || opcode(e) == ToolGlobals.OPCODE_prime;
		final OpDefNode odn = definition(e);
		if (odn != null) {
			primed(odn.getBody(), prime, res, seen);
		}
		for (final ExprOrOpArgNode a : ((OpApplNode) e).getArgs()) {
			primed(a, prime, res, seen);
		}
	}
}
