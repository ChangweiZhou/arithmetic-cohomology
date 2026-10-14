# Native Cartier-line H0: checked finite and projective receiver

Checked 2026-10-14, final audit at 19:02:06 UTC, on `codex/mumford-branch`.

## Closed critical-path gap

For the genuine relative effective Cartier divisor `E : RelEffCartierDivisor p` and actual line sheaf `L : E.D.Modules` with `LocallyRankOne L`, [CartierLineH0FiniteCore.lean](../RequestProject/DRR/Divisor/CartierLineH0FiniteCore.lean) now proves:

- `cartierLineSections_invertible`: the actual scalar-restricted global sections of `L` form an invertible module over the literal ring `Γ(E.D, ⊤)`.
- `cartierLineH0_finite`: the native `HR (baseHom (E.ι ≫ p)) L 0` is finite over the original base ring.
- `cartierLineH0_projective`: that same native H0 is projective over a Dedekind base.

The proof constructs genuine finite affine frames, uses `lineFrameIso` and the already checked `rs_chartSec_invertible`, derives coefficient-algebra finiteness from the actual finite structural map using `finite_app` and `ΓSpecIso`, and transports through `H0LinearEquiv`. Finally, `H0_projective` applies to the now-proved finite native module.

There is no ambient-curve cohomology finiteness, LCI, global-basis, replacement-carrier or finite-H0 assumption. The generic receiver does not import the LCI-specific original Cartier-algebra wrapper.

## Exact validation

Three focused targets passed, in order:

1. Unchanged original `AffineCommonFramesCore.lean`, SHA256 `49c0c454e37d06e2fea095b2568614efc27f3254504a2ac6ba16f9d3c7b971c2`.
2. `CartierLineH0FiniteCore.lean`, SHA256 `b77b2928520339baacd6b710cf606e74278015faae2600c777fc697f113ac639`.
3. [MumfordCartierLineH0FiniteAudit.lean](../Verification/MumfordCartierLineH0FiniteAudit.lean), SHA256 `fffcf076a4d352de49c951f32f6f10814fbd9fa4579b05fe818157be4edf11d0`.

The ordinary audit prints axioms of `affineCommonFrames` and all three receiver results. All four reports contain only `propext`, `Classical.choice` and `Quot.sound`; no `sorryAx` or additional axiom occurs. The three-call terminal receipt has SHA256 `1d4edbf95db0576dcc7de6b45b5ec7c0e62e2177d32651c420c7fcfde0cba91f`.

Each target used its own genuine header metadata and exact qualified imports. The dependency scope contained 32 source files with 29 retained checked families; the restored affine-frames source received a fresh check. Source comments recording prior candidate status are retained byte-for-byte and superseded by this validation note. This is focused acceptance, not a whole-branch build.

## Next unchanged original-object obligation

Item 1 in the [current gap register](MUMFORD_REMAINING_GAPS_CURRENT.md) remains open: attach this result to the actual original `omegaLine` and `omegaSquaredSheaf` restrictions, their genuine H0-to-chart maps, literal B-actions, P/T coefficient modules and balanced multiplication. Reuse the checked original Cartier algebra, affine charts and H0 transports. The original adjunction carrier and its receiving specialization must be checked without substituting an alternate omega model.

The later literal determinant-ideal attachment, full atlas comparison, cross-prime descent, intrinsic Deligne pairing, canonical Mumford-13 section and same-map metric comparison remain separate open gaps. DRR's supported H1 vanishing and native integral H0 row are already checked and are not reopened.
