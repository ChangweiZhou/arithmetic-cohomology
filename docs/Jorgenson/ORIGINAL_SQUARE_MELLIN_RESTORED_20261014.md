# Original square completed Mellin and zeta normalization

The original `squareCompletedMellin₀`, `squareCompletedMellin`, and `squareRegularizedZeta` now pass focused producer checks and an ordinary seventeen-declaration audit. Session 61516 accepted both producers; its audit stopped before the compiler due to an inappropriate audit module header. The header-only repair passed as audit session 26200, final 2026-10-14 07:48:32 UTC. All reports contain only standard axioms.

Every original public name, statement and body is preserved. The completed Mellin function is constructed from the checked literal square theta WeakFEPair. Its Mellin identity for Re(s)>1, entire regular part, functional equation, residues, and finite part are proved on that object. The original regularized zeta has value -1 at zero and equals `(4π)^(-s) * squareCompletedMellin(s) / Gamma(s)` away from zero.

Two import-only cores avoid the unrelated broad theta chain. Both old compatibility facades retain their public imports and remain **uncompiled**. This is a bounded local result, not a full-build pass.

The immediate remaining identification is the original `squareRegularizedZeta_hasSum`/`dirichlet`: actual PositiveIndex, eigenvalues `4π²|k|²`, and heat `theta(4πt)-1`. The accepted original lattice convergence can provide its summability input to Mathlib's existing Mellin interchange. No determinant value or spectral agreement is inferred from this normalization alone.

Package protected locally; no remote publication attempted. Source/movement/artifact and terminal metadata remain local.
