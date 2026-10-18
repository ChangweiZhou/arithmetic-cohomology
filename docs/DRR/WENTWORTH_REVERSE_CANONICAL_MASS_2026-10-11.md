# Wentworth reverse sweep: (4.24) -> (5.3) -> (5.8) (2026-10-11)

Repository branch: `codex/wentworth-reverse-sweep`, independent of the live forward `codex/wentworth-branch`. Source: Wentworth, *Precise Constants in Bosonization Formulas on Riemann Surfaces I* (2008), equations (4.1), (4.24), (5.3), (5.5), (5.8), and Lemma 4.9; https://math.umd.edu/~raw/papers/bose.pdf .

## Mathematical reduction

W08 (4.1) defines the Arakelov probability form using the **genus-`g`** factor `1/g` and the inverse imaginary part of the period matrix. In a local holomorphic coordinate, its real density is the real Hermitian quadratic
`(1/g) sum_{i,j} (Im Ω)⁻¹ᵢⱼ Re(ωᵢ conjugate(ωⱼ))`.
In separating plumbing, `g=g_++g_-`. On the plus component (4.24) says the first `g_+` differential coefficients approach the plus normalized basis and the other `g_-` coefficients vanish. The period matrix approaches the block diagonal `diag(Ω_+, Ω_-)`. Consequently its inverse imaginary part approaches `diag((Im Ω_+)⁻¹,(Im Ω_-)⁻¹)` once positive-definiteness/non-singularity and continuity of inversion have been attached.

The full four-block density therefore tends to
`(1/g) sum_{i,j<=g_+} (Im Ω_+)⁻¹ᵢⱼ Re(ω⁺ᵢ conjugate(ω⁺ⱼ)) = (g_+/g) ρ_+`.
**Caution:** the bottom-right inverse-period block tends to the nonzero minus-side inverse matrix, not zero. Its *contribution* vanishes because the minus differential coefficients tend to zero.

The integral over `R_t^+` is not justified by pointwise convergence alone. Extend the variable density by zero from `R_t^+` to a *fixed* reference-measured limiting component. For almost every fixed point `x ≠ p_+`, membership `x ∈ R_t^+` is eventually true, and the extended density has the above pointwise limit. If the extended densities are AE-measurable and bounded eventually by a single integrable envelope, Mathlib's `tendsto_integral_filter_of_dominated_convergence` yields convergence of integrals. Since the normalized component form has total mass 1, the limit is `g_+/g`. Repeat with plus and minus swapped to get `g_-/g`. These are the two true `muT` hypotheses previously left open in `WentworthReverseNormal58`.

Combining the new mass result with the exact curvature and outward Stokes identities in the preceding reverse sweep yields the one-sided (5.8) limit `-g_other/g`, so the two boundary-normal anomaly limits sum to **-1**.

## New source modules

1. `RequestProject/Archimedean/WentworthReverseCanonical53.lean` constructs a genuine finite double sum over the four inverse-period blocks and proves entrywise-limit continuity and the exact `g_here/g` normalization. No `mu_t -> (g_here/g)mu_here` limit is taken as an input.
2. `RequestProject/Archimedean/WentworthReverseMass53.lean` uses *Mathlib's actual dominated convergence theorem* with a moving indicator domain and an explicit uniform integrable envelope. Its principal statement `canonical_component_mass_from_424` derives integrated (5.3) directly from the four block limits and normalized differential coefficient limits.
3. `RequestProject/Archimedean/WentworthReverseNormalFrom424.lean` composes this mass theorem with the earlier exact curvature/Stokes reduction to eliminate the former assumed `hMuT` mass-limit leaf on each component of (5.8).

## Still open and independently checkable

- **Genuine W08 (4.24)**: construction and normalized convergence of the holomorphic basis on a plumbing family. The existing smooth canonical-section/cohomology infrastructure does **not** yet construct periods, an A-period-normalized genus-g basis, or a plumbing family.
- **Inverse period-block limit**: deduce the four assumed entrywise limits from the stated block-diagonal `Ω_t` limit and nonsingularity of `Im Ω_±`; Mathlib has `continuousAt_matrix_inv` (in `Mathlib.Topology.Instances.Matrix`), and `Matrix.fromBlocks` gives the correct block indexing. This is an algebraic/topological substep, separate from constructing actual periods.
- **Uniform collar control**: prove the single integrable envelope from Lemma 4.9's uniform plumbing-coordinate bounds plus compact-away-from-node convergence. The DCT does **not** supply this bound automatically; it is explicit in the Lean signature.
- **Measure/geometric identifications**: attach the local quadratic densities to the actual canonical (1,1)-forms with the correct orientation and coordinate area Jacobian. Prove the limiting component's normalization `∫ μ_±=1` and a.e. eventual membership of points in the punctured family.
- **Stokes/curvature**: the previous reverse producer retains explicit geometric hStokes/hCurvature inputs, not an unconditional surface theorem.
- **Other anomaly leaves**: (5.4), (5.6), and (5.7); BFK, disk determinant, jump trace class, and delta degeneration remain independent.

## Verification honesty

These three sources are **proof candidates**, written without `sorry` or custom `axiom` declarations. There is no usable local Lean/lake or Mathlib cache in this runtime; no GitHub Actions minutes were spent. No claim of successful Lean elaboration, complete recursive axiom audit, or proof of Wentworth Theorem 1.3 is made.

The next backward target should be the **uniform collar envelope and period-matrix inverse limit**, which are closer to Lemma 4.9 and equation (4.24) than any additional generic operator estimate.