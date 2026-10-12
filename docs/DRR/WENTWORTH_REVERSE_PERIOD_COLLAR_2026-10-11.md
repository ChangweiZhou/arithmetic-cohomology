# Wentworth reverse sweep — period inversion and Lemma 4.9 collar bound

**Date:** 2026-10-11. **Branch:** `codex/wentworth-reverse-sweep`.
**Paper:** Wentworth, *Precise Constants in Bosonization Formulas on Riemann Surfaces I* (2008), equations (4.1), (4.10), (4.11), (4.24), (5.3), (5.8), Lemma 4.9.
Source: https://math.umd.edu/~raw/papers/bose.pdf

## Reverse-chain improvement

Previous reverse producer: (5.8) is reduced to Stokes/Arakelov curvature and the two normalized mass limits (5.3); the latter are reduced to finite Hermitian density limits, moving-domain dominated convergence, and an integrable envelope.

**This iteration:**
1. Derives rather than assumes the four inverse-imaginary-period block limits from the complex block-diagonal limit of (4.24). An exact inverse of a block-diagonal matrix follows via `Matrix.inv_eq_left_inv` and `Matrix.fromBlocks_multiply`. The nonsingular inverse is continuous at the limiting matrix using `continuousAt_matrix_inv` and `NormedRing.inverse_continuousAt`, with the determinant supplied by the product of limiting determinants. The upper-left inverse tends to `(Im Omega_+)^-1`, the lower-right inverse tends to **`(Im Omega_-)^-1`**, and both off-diagonal blocks tend to zero. Neither diagonal inverse block is assumed to vanish.
2. Derives nonsingularity of the limiting imaginary period matrices from their positive definiteness using Mathlib's `Matrix.PosDef.det_pos`. The geometric Riemann-bilinear positivity remains a named source obligation, not invented.
3. Uses the original Lemma 4.9 formulas `W_+=(t/z)h+f+(t²/z²)g` and `W_- = -(t/z)h-(t/z²)f-tg`. On `0<|z|<=1`, `|t|<=|z|²`, all three scalar multipliers of each germ have norm <=1, yielding `|W_±|<=H+F+G` for uniform bounds on the analytic f,g,h. In particular the t/z² term is merely O(1) at the innermost circle, **not** o(1). A separate lemma proves `|z+t/z|<=2R` and `|t|<=R²` when `|z|<=R`. This confines their arguments to a fixed compact polydisk, the correct starting point for deriving the coefficient bounds from analyticity.
4. Proves an explicit upper bound for the full finite Hermitian block sum from entrywise inverse-period bounds and coefficient bounds, including all four blocks. After division by the total genus, the canonical density is bounded by `2 g K U²` (intentionally coarse).
5. Uses finite mass of a fixed reference component to construct a constant integrable DCT majorant. The theorem `canonical_component_mass_from_424_uniform` consequently removes the **independently assumed** majorant from the previous moving-domain proof. Its period and coefficient bounds are required only **eventually** near t->0, not globally in the plumbing parameter.

## New Lean producers

- `WentworthReversePeriodInverse424.lean`: `inverse_real_period_blockDiagonal`, `inverse_real_period_tendsto`, `inverse_real_period_four_blocks`, `imaginary_period_tendsto`, `imaginary_period_fromBlocks`, `inverse_imaginary_period_four_blocks`.
- `WentworthReverseRiemannBilinear.lean`: `period_imaginary_det_isUnit` from positive definite matrices; `inverse_imaginary_period_blocks_of_posDef`.
- `WentworthReverseCollar49.lean`: `plumbing_collar_ratio_bounds`, `three_holomorphic_terms_bounded`, `collar49_plus_bound`, `collar49_minus_bound`, `collar49_analytic_argument_compact`.
- `WentworthReverseCanonicalEnvelope.lean`: `hermitian_real_pair_bound`, `realHermitianBlock_uniform_bound`.
- `WentworthReverseEnvelope53.lean`: `fourBlockCanonicalDensity_uniform_bound`, `canonical_fourBlock_majorant_integrable`, `canonical_indicator_bound_from_coefficients`.
- `WentworthReverseMassFromBounds53.lean`: `canonical_component_mass_from_424_uniform`, now accepting eventual (asymptotic) entry/field bounds instead of a DCT majorant.

All modules reuse the previous reverse `realHermitianBlock`, `fourBlockCanonicalDensity`, and DCT producer. The forward Wentworth DtN agent is unaffected.

## Explicit remaining leaves

- **True normalized abelian differentials and period family:** W08 (4.24) requires a genuine separating plumbing family, A-period-normalized holomorphic bases, complex period convergence, and positivity of the imaginary period matrices via Riemann bilinear relations. The source files now establish all finite matrix consequences *given* those inputs.
- **Holomorphic coefficient functions f,g,h:** construct Lemma 4.9's analytic f,g,h from the local plumbing family and obtain their actual common compact-polydisk bound by continuity. The numerical annular and localization inequalities are established at source level; the analytic family is not.
- **Actual canonical density / integration:** the numerical `fourBlockCanonicalDensity` must be identified with the original Arakelov (1,1)-form in each coordinate chart, including orientation and real-volume normalization. The density's chartwise bounds must be patched over compact-away-from-node charts using a fixed finite reference measure; the limiting mass normalization is not to be inserted as a definition.
- **Finite-surface geometry:** original exterior Stokes, conformal curvature, (5.4)/(5.6)/(5.7), BFK, disk determinant, jump determinant, and delta degeneration remain separate and are not proved by this period/collar iteration.

## Source/API checks, verification boundary

- The branch is pinned to Lean 4.28.0 / Mathlib rev `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
- Verified the relevant upstream Mathlib *source declarations* at that pinned revision: `continuousAt_matrix_inv`, `Matrix.inv_eq_left_inv`, `Matrix.fromBlocks_multiply`, `Matrix.det_fromBlocks_zero₂₁`, `NormedRing.inverse_continuousAt`, `Matrix.PosDef.det_pos`, and `tendsto_integral_filter_of_dominated_convergence`.
- All new modules are **uncompiled Lean proof candidates**. Lean/lake and a usable Mathlib build cache are unavailable in the runtime; no hosted Actions checks were invoked. Source names existing upstream is **not** proof that any new file elaborates. No successful recursive `#print axioms` report is claimed, and there is no claim of unconditional Wentworth Theorem 1.3.
- No source declares a custom `axiom` or `sorry` proof hole. The distinction between a conditional proof and a completed geometric theorem is unchanged.

**Next reverse iteration:** tie the Lemma 4.9 compact-polydisk coefficient bounds and the reconstructed inverse-period blocks directly to the actual normalized differential fields in the original complex fibre, making the (5.3) mass limit a statement on genuine Arakelov forms rather than numerical functions. Keep the (5.4)/(5.6)/(5.7) branches independent; avoid redoing the forward DtN estimates.
