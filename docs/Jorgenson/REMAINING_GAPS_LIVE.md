# Jorgenson: current mathematical and validation gaps

As of 2026-10-15 12:06 UTC. Branch: `jorgenson/branch`.
Earlier verified remote proof/publication baseline: [`7c524e8a791e44c8b441d1d7e05dabd2e81c3475`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/7c524e8a791e44c8b441d1d7e05dabd2e81c3475).

This is the authoritative current register; earlier “current”, “next” and publication-hold prose is superseded where it conflicts. The [complete previous register and iteration history](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/7c524e8a791e44c8b441d1d7e05dabd2e81c3475/docs/Jorgenson/REMAINING_GAPS_LIVE.md) remain preserved at that pinned revision. Checked/published work is separated from open mathematical construction, authored-but-unvalidated candidates and operational/publication work. Focused acceptance applies only to exact covered sources, not an entire branch or broad import facade. The preceding update closed the actual general-period auxiliary derivative, raw derivative transfer and raw scalar eta determinant. The preceding cover update checked the original full signed heat direct sum. This update checks actual cover/spin zero counts, the covering expansion and the cutoff-remainder direct sum with twelve focused reports. Earlier publication and validation descriptions are retained as history; the previously checked complex-neighborhood-zero scaling remains closed.

## Checked and published; remove from the open queue

- The actual square scalar operator comes from the genuine complex C² differential graph closure, with the constructed complete Fourier basis and original positive spectrum. Its spectral anchor joins the genuine Dirichlet series, regularized zeta and eta determinant: [ForwardSquareGeometricSpectralAnchor.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/7c524e8a791e44c8b441d1d7e05dabd2e81c3475/RequestProject/Jorgenson/ForwardSquareGeometricSpectralAnchor.lean), [ForwardSquareOriginalSpectralDeterminantEtaCore.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/7c524e8a791e44c8b441d1d7e05dabd2e81c3475/RequestProject/Jorgenson/ForwardSquareOriginalSpectralDeterminantEtaCore.lean). The scale is 4π²(m²+n²); the determinant is |eta(i)|⁴. The zero-index theorem concerns the sole zero basis index, not an additional whole-kernel-span theorem.
- General-period quadratic/shifted heat summability, Gaussian/Poisson interchange, the two-stage Poisson and reciprocal theta equation, actual spectral control, the HeatTwoTerm O(t) remainder, WeakFEPair and auxiliary theta Mellin receiver are checked and published. See [ForwardEllipticAreaOneThetaPoissonCore.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/7c524e8a791e44c8b441d1d7e05dabd2e81c3475/RequestProject/Jorgenson/ForwardEllipticAreaOneThetaPoissonCore.lean) and [ForwardEllipticAreaOneThetaMellinCore.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/7c524e8a791e44c8b441d1d7e05dabd2e81c3475/RequestProject/Jorgenson/ForwardEllipticAreaOneThetaMellinCore.lean). Lambda is meromorphic; Lambda-zero is the entire regular part. The checked HasMellin statement is on Re(s)>1.
- Previously completed square/row/eta and source-bound recovery packets are included in baseline `7c524e8a`. Their specific checked scope does not establish the general arbitrary-period endpoint below.

## Newly checked paper Sections 5, 6, 8 and 9 in Jorgenson's normalization: 2026-10-28

Receipt: `verification/jorgenson-paper-sections-5-6-8-9-20261027/receipt.json`.
Audit: 26 axiom reports, using only the standard three axioms.

The statement-by-statement map of the 2019 paper is now in
[PAPER_STATUS.md](PAPER_STATUS.md). Proved in this packet:

- **Sections 5–6:** Thm 5.1, Prop 6.1, Lemma 6.2, the §6 determinants and structure constants,
  Thm 6.3 and a(0) = 6c_{Δ^c,Ar}.
- **Section 8:** (8.3), Thm 8.2 and (8.8)–(8.9).
- **Section 9:** Thm 9.2, Thm 9.3, Cor 9.4 (O-part) and (9.6)–(9.7).

**Corrections to the printed text,** each with a Lean witness:

- the µ_ca determinant constant is 3, not 1;
- (9.1) needs the sign −2r·a;
- the O(1)-part of Cor 9.4 and the final remark are normalization slips.

## Whole branch compiles and is axiom-clean: 2026-10-28

Receipt: `verification/jorgenson-whole-branch-sweep-20261027/receipt.json`.

- **Full build.** All 388 `RequestProject/Jorgenson` modules build against Lean 4.28.0 / Mathlib
  v4.28.0 (3515 jobs, no errors).
  - The repairs were proof-only, apart from three recorded exceptions:
    - `IsOpenQuotientMap` moved to the root namespace, so its namespace changed;
    - two subtype-topology instances were added on `OriginalSpinAssociatedLocalTotal` and
      `OriginalSpinAssociatedFiber`.
  - `λ` binders were renamed because `λ` is now a keyword.
- **Axiom sweep.** Every theorem and definition in `ArithCoh.Jorgenson` was checked.
  - The sweep runs in 10 import chunks (`Verification/JorgensonSweep/Chunk*.lean`).
  - None depends on any axiom beyond propext, Classical.choice and Quot.sound; in particular no
    `sorryAx`.
  - A planted-`sorry` negative control is reported by the same code.

**Scope.** This certifies that every stated Jorgenson theorem is *proved*. It does not certify
that a statement is the right formalization of the corresponding paper claim.

- Modules whose docstrings still say "uncompiled source candidate" are now compiled and proved as
  stated.
- Their mathematical adequacy for the J09/J11–J15 endpoints is still judged by the open entries
  below.
- The "aggregate facade/import compatibility and a whole-branch build remain unverified" clause of
  the validation boundary is superseded.

## Newly checked genus-one consistency of Wentworth's constants: 2026-10-27

Receipt: `verification/jorgenson-genus-one-wentworth-consistency-20261027/receipt.json`.
Audit: 3 axiom reports, using only the standard three axioms.

`ForwardGenusOneWentworthConsistency.lean` proves two things:

- **Prop. 3.3 at g = 1.** a(1) + c₁ + 8 log 2π = 0, with the spectral a(1) = 0.
- **Eq. (2) at g = 1.** δ = c₁ − 6 log(λ(M) det Im Ω), with λ(M) det Im Ω = Det*Δ_Ar = b|η|⁴ taken
  from the checked Arakelov determinant.

Faltings' explicit genus-one value δ(E) = −log((Im τ)⁶|η|²⁴) − 8 log 2π enters as a **named input**
(Faltings 1984). It is not derived from Faltings' Green-function definition; that derivation belongs
to J15.

## Newly checked ζ′(−1) anchor and genus-zero constants (convention note §3.3): 2026-10-27

Receipt: `verification/jorgenson-zeta-prime-neg-one-anchor-20261027/receipt.json`.
Audit: 8 axiom reports, using only the standard three axioms.

`ForwardZetaPrimeNegOneAnchor.lean` fixes the Wentworth parameter as ζd := Re ζ′(−1) from Mathlib's
`riemannZeta`. It then proves the following, all for norms and real parts, with no realness of
ζ′(−1) assumed:

- log‖det′Δ_S²‖ = ½ − 4ζd and log‖det D²_S²‖ = −8ζd.
- `deligneA0 ζd` = −6 log‖det′Δ_S²‖ + 2 + 2 log 4π.
- `wC0 ζd` = 6 log‖det′Δ_S²‖ − 2 − 6 log 2π − 2 log 2.
- F.03's log C(g) = (2g−2)(ζ′(−1)/ζ(−1) + ½) has real part `gilletSouleAg ζd g`. This uses
  ζ(−1) = −1/12.

The genus-zero constants are therefore tied to actual spectral determinants, not to a free real
number.

## Newly checked J10: genus-one Deligne constant a(1) = 0: 2026-10-27

Receipt: `verification/jorgenson-genus-one-deligne-constant-20261027/receipt.json`.
Audit: `Verification/JorgensonGenusOneDeligneConstantAudit.lean`, with 13 axiom reports. All use
only the standard three axioms.

**Endpoint** `genusOneDeligneConstant_package` (`ForwardGenusOneDeligneConstant.lean`). Wentworth's
addendum, Definition 3.2, reads

  −a/4 = log T(χ⊗Δ) + ½ log λ(M) − log ‖ϑ‖²(χ).

Evaluated in genus one, it gives **a(1) = 0** for each of the three nontrivial spin characters
(χ = 1/2, τ/2, 0, with Δ = (1+τ)/2). The inputs are:

- **The theta-null/eta identities** (`ForwardJacobiThetaNullEta`), derived from the Jacobi triple
  product:
  - θ(½,τ)η(τ) = η(τ/2)²;
  - e^{πiτ/4}θ(τ/2,τ)η(τ) = 2η(2τ)²;
  - e^{πi/12}θ(0,τ)η(τ) = η((τ+1)/2)².
- **The checked spin determinants** (gap 3) and λ(M) = |η|⁴ (Arakelov packet). Together they give
  T·λ^{1/2} = ‖ϑ‖²_Fay(χ).
- **ζ_spin(0) = 0.** Hence T is unchanged by any constant rescaling of the operator, which covers the
  area-one Arakelov metric and the Dolbeault factor.

This removes J10 from the open queue. It is Deligne's Remark 11.5 in Wentworth's normalization, and
it is consistent with Prop. 3.3: a(1) + c₁ + 8 log 2π = 0.

**Normalization caveats.**

- ‖ϑ‖ uses Fay's normalization e^{−2π(Im z)²/Im τ}|θ|², with no (det Im Ω)^{1/2} factor. This is the
  normalization in which Definition 3.2 is modular invariant.
- The labelling χ ↔ spin character is the standard Jacobian dictionary, recorded in
  `genusOneSpinPoint`.

## Newly checked Jacobi triple product (input to J10): 2026-10-27

Receipt: `verification/jorgenson-jacobi-triple-product-20261027/receipt.json`.
Audit: `Verification/JorgensonJacobiTripleProductAudit.lean`, with 9 axiom reports. All use only
the standard three axioms.

**Endpoint** `jacobi_triple_product` (`ForwardJacobiTripleProduct.lean`). For Im τ > 0 and every z,
Mathlib's `jacobiTheta₂ z τ` equals ∏(1−x^{n+1}) · ∏_{m≥0}(1+q^{2m+1}w)(1+q^{2m+1}w⁻¹), where:

- q = e^{πiτ}, x = q² and w = e^{2πiz};
- the Euler factor is Mathlib's eta product `∏'(1 − eta_q n τ)`, which is nonzero.

**Proof route.**

- Gaussian binomials (`ForwardJacobiQBinomial`): the q-Pascal recursion, Rothe's identity, the closed
  form [a+b,a](x;x)_a(x;x)_b = (x;x)_{a+b}, the norm domination and the uniform real bound.
- The finite triple product, obtained from Rothe with x = q², t = q^{1−2N}w.
- [2N, N+n] → 1/(x;x)_∞, then Tannery's theorem.

This is the theta-side input for the genus-one Deligne constant a(1) = 0 (J10).

## Newly checked Arakelov normalization of the torus determinant (convention note §3.4): 2026-10-27

Receipt: `verification/jorgenson-elliptic-arakelov-determinant-20261027/receipt.json`.
Audit: `Verification/JorgensonEllipticArakelovDeterminantAudit.lean`, with 7 axiom reports. All use
only the standard three axioms.

**Module** `ForwardEllipticArakelovScalarDeterminant.lean`. It proves:

- ζ_raw(0) = −1, read off the heat-zeta definition. The rescaling theorem no longer takes this as a
  hypothesis.
- The Arakelov area-one Laplacian b·Δ_raw has the Dirichlet series Σ(bλ_k)^{−s} on Re s > 1.
- Det*Δ_Ar = b|η(τ)|⁴ = (b^{1/4}|η(τ)|)⁴ = ‖η‖⁴.
- λ(M) := Det*Δ_Ar/(A(M)·det Im Ω) = |η(τ)|⁴ in genus one, with A(M) = 1.

This closes the "small, Lean" action of `docs/DRR_JORGENSON_CONVENTION_RECONCILIATION_2026-10-27.md`
§3.4. The Dolbeault factor 2, the L² 1/2π and the Quillen comparison remain separate.

## Newly checked genus-zero sphere zeta continuation and ζ′(0) (J16 scalar): 2026-10-27

Same environment and limits as gaps 1–3. Receipt:
`verification/jorgenson-sphere-zeta-continuation-20261027/receipt.json`. Audit:
`Verification/JorgensonSphereZetaContinuationAudit.lean`, with 22 axiom reports. All use only
propext, Classical.choice and Quot.sound, and `check_source.py` reports no findings.

**Endpoint** `originalSphereZeta_continuation_package` (`ForwardSphereZetaContinuationCore.lean`).
The original round-unit-sphere positive spectrum l(l+1) with multiplicity 2l+1
(`ForwardSphereScalarSpectralInputs`) has spectral zeta
ζ_S²(s) = Σ_{l≥1} (2l+1)(l(l+1))^{-s}. The packet proves:

- **Identity.** For Re s > 1, ζ_S²(s) = 2ζ(2s−1) − 1/2 − (s²/2)(2ζ(2s+1) − 1/2) + G(s).
  - ζ is Mathlib's `riemannZeta`.
  - G = Σ g_l is an explicit remainder with ‖g_l(s)‖ ≤ 6‖s‖²K(‖s‖)/l² for Re s ≥ −1/2.
- **Continuation.** The pole of ζ(2s+1) at s = 0 is cleared using Mathlib's entire regular part
  ζ(w) − 1/((w−1)Γℝ(w)). The continued function is holomorphic on {Re s > −1/2, s ≠ 1}.
  - It agrees with the original real Dirichlet series `originalSphereScalarPositiveZeta` for real σ > 1.
- **Values.** ζ_S²(0) = −2/3 and ζ_S²′(0) = 4ζ′(−1) − 1/2.
  - Hence log det′Δ_S² = 1/2 − 4ζ′(−1) for the round unit sphere.
  - ζ′(−1) is `deriv riemannZeta (-1)`; no Glaisher constant or sphere determinant is assumed.

**Modules.**

- `ForwardSphereZetaElementaryBounds`: even exp Taylor remainders and the |x²/(1+x) − log(1+x)²| ≤ 8x⁴ comparison.
- `ForwardSphereZetaRemainder`: the remainder G, its holomorphy, and ‖G(s)‖ ≤ C‖s‖², which gives G(0) = G′(0) = 0.
- `ForwardSphereZetaContinuationCore`: the Dirichlet identity, pole clearing, continuation, value and derivative.

**Spin companion** `originalSphereDiracZeta_package` (`ForwardSphereSpinZetaCore.lean`).

- Receipt: `verification/jorgenson-sphere-spin-zeta-20261027/receipt.json`.
- Audit: 7 axiom reports, using only the standard three axioms.
- Result: D² has eigenvalue (k+1)² with multiplicity 4(k+1). This gives:
  - ζ_{D²}(s) = 4ζ(2s−1);
  - ζ_{D²}(0) = −1/3;
  - ζ_{D²}′(0) = 8ζ′(−1), so log det D² = −8ζ′(−1).
- The multiplicities are stated as spectral input; they are not yet derived from spinor harmonics.

**Still open.**

- The identification of the harmonic-polynomial count with the actual P¹ Laplace eigenspaces.
- The Arakelov/Faltings metric rescaling of the sphere, and the spin (Dirac) sphere spectrum.
- The genus-zero anchor in the Faltings normalization.

## Newly checked genus-one spin determinants in eta form (gap 3): 2026-10-27

Same environment and limits as gaps 1–2. Receipt:
`verification/jorgenson-spin-cover-three-twisted-eta-20261027/receipt.json`. Audit:
`Verification/JorgensonSpinCoverThreeTwistedEtaAudit.lean`, with 46 axiom reports. All use only
propext, Classical.choice and Quot.sound, and `check_source.py` reports no findings.

**Endpoint** `originalThreeSpinFourierDeterminants_eq_eta` (`ForwardSpinCoverThreeTwistedEta.lean`).
For real a and b > 0, with τ = a + ib, the zeta-regularized determinants of the three nontrivial
half-spin characters of the flat torus are:

| Character | Determinant |
|---|---|
| x | \|η(τ/2)\|⁴ / \|η(τ)\|⁴ |
| y | 4·\|η(2τ)\|⁴ / \|η(τ)\|⁴ |
| diagonal | \|η((τ+1)/2)\|⁴ / \|η(τ)\|⁴ |

Supporting results:
- the cover determinant with primitive-period rescaling, `originalCoverDeterminant_eq_eta_general`;
- the cover factorization det_cover = det_scalar · det_spin;
- the reduced-modulus Dirichlet and pole-clearing identities.

The normalization is the raw Fourier spectrum 4π²/b²·|mτ − n|² on the torus of area b, with
zero modes dropped. The conversion to the Arakelov/Faltings normalization is item 3.4 of
`docs/DRR_JORGENSON_CONVENTION_RECONCILIATION_2026-10-27.md`; it is not applied here.

**Repairs along the import closure** (proof-only; no statement changed). The closure includes the
Lambert/Epstein facade chain, which had never compiled because of a dead
`import Mathlib.Tactic.Omega`; with that import removed it now compiles.
- `ForwardEllipticFractionalShiftBound`: its row bound cited
  `AntitoneOn.tsum_add_one_le_integral` and `AntitoneOn.integral_le_tsum`, which do not exist in
  Mathlib. It is now derived from the already checked
  `actualFractionalShiftedRow_uniform_integral_bound_pos`.
- The remaining fixes are Mathlib API updates (Gamma composition, `HasDerivAt.mul` form, complex
  powers) and a reserved-token rename.

**Still not compiling, outside this closure.** `ForwardSphereScalarSpectralInputs` and
`ForwardSpinIntegerParitySummation` have had their dead import removed but still fail. The sphere
module is part of the genus-zero track (gap 6).

**Next.** Intrinsic spin geometry (J09) and the genus-one anchor in the Faltings normalization
(J10), and in parallel the genus-zero sphere zeta (gap 6).

## Newly checked cover Mellin direct sum (gap 2): 2026-10-27

Same environment and limits as gap 1 below. Receipt:
`verification/jorgenson-original-cover-mellin-direct-sum-20261027/receipt.json`. Audit:
`Verification/JorgensonOriginalCoverMellinDirectSumAudit.lean`, with 11 axiom reports. All of
them use only propext, Classical.choice and Quot.sound, and `check_source.py` reports no findings.

**Now compiling and audited**, in `ForwardSpinCoverMellinDirectSum.lean`:
- `originalCoverMellinRemainder_differentiableAt`: the cover Mellin remainder is holomorphic on
  Re(s) > −1.
- `originalCoverMellinRemainder_eq_scalar_add_spin`: additivity of the Mellin remainders.
- `originalCoverZeta_eq_scalar_add_spin`: the analytic direct sum
  **Z_cover(s) = Z_scalar(s) + Z_spin(s) for Re(s) > −1**.
- `originalEllipticScalarZeta_zero` and `originalEllipticCoverZeta_zero`: both are −1 at s = 0.

**On its import path**, proof-only repairs made these compile:
- `ForwardSpinEllipticZetaZero`: Z_spin(0) = 0, and Z_spin′(0) = M_R(0) − b/4π.
- `ForwardSpinEllipticZetaDirichlet`: Z_spin is the positive Dirichlet series on Re(s) > 1.
- `ForwardFlatTorusZeroMode`.

The repairs consisted of Mathlib API renames, line breaks after field-access dots, and
`1 ≤ E.time` goals proved by `rfl`. No statement changed.

**Next (gap 3):** the cover determinant and the three spin η-determinants
(`originalCoverDeterminant_eq_eta_general`, `ForwardSpinCoverThreeTwistedEta`). These need
M_R(0) evaluated as a theta-characteristic logarithmic norm.

## Newly checked cover summability and spectral control (gap 1): 2026-10-27

Built and audited locally under Lean 4.28.0 with Mathlib `v4.28.0`. Mathlib was compiled from
source here because the prebuilt cache hosts are unreachable from this environment. The limits
were 180 s, 6500 MiB, one thread and default heartbeats. Receipt:
`verification/jorgenson-original-cover-spectral-control-20261027/receipt.json`.

- **Statements moved unchanged into a new core.** `spinDoubleCoverHeat_summable` and
  `spinDoubleCoverSpectralControl` were moved into
  [ForwardOriginalSpinCoverSpectralControlCore.lean](../../RequestProject/Jorgenson/ForwardOriginalSpinCoverSpectralControlCore.lean).
  Their former proofs referred to the undefined `coverEigen`.
  - Summability follows from scalar and spin Gaussian summability through
    `spinDoubleCoverParityEquiv`, using `Summable.sum` and `Equiv.summable_iff`.
  - The growth constant `2(b/4π + K)` comes from `spinDoubleCoverHeat_twoTerm`.
- **Facade now compiles.** `ForwardSpinCoverSpectralControl.lean` is an import-preserving facade
  with no declarations of its own, and it now compiles. It is no longer explicitly uncompiled.
- **Proof-only repairs in `ForwardFlatTorusSpinOriginalHeat.lean`**, which previously did not
  compile:
  - `spinHalfFourierHeat_upper_bound`: the let-bound coercivity is now an opaque variable, and the
    redundant `ring`/`rfl` were removed.
  - `spinHalfFourierHeat_largeTime`: the reserved token `hλ` was renamed. A defeq timeout between
    `exp (-1 * x)` and `exp (-x)` is avoided by normalizing explicitly.
- **Gates.** The audit is `Verification/JorgensonOriginalSpinCoverSpectralControlAudit.lean`.
  All five declarations use only propext, Classical.choice and Quot.sound (`check_axioms.py`
  passed), and `check_source.py` reports no findings.
- **Unblocked.** Cover Mellin convergence and the cover zeta direct sum (gap 2) can now build on
  `SpectralControl` for the cover.

## Newly checked raw heat/Mellin scaling: published

At 2026-10-14 14:31:27 UTC, focused run `actual39169` and ordinary audit3 accepted:

- `SpectralControl.positiveHeatFunction_eq` in `ForwardHeatPositiveFunctionIdentityCore.lean`;
- `originalScalarPositiveHeat_eq_areaTheta` and `originalScalarPositiveHeat_mellin_eq_completed` in `ForwardEllipticAreaOneMellinScalingCore.lean`.

For real a, b>0 and t>0, the actual raw positive heat equals Theta(4πt/b)−1. For complex s with Re(s)>1 its Mellin transform is (4π/b)^(-s) Lambda(s). Audit3 uses only propext, Classical.choice and Quot.sound; source-bound reconciliation covered 51 families/714 artifacts. Capture SHA256: `fa8c241ce634e385fc10727285cb9a87315cadbb6b6db02ca0c0e020aeda9d23`; independent review SHA256: `4940481a869de80aacc6d2dde036134f908263cf107b516a3dfcf57a8e717bf2`.

These two core sources and their exact six-file source/facade/audit/note packet were published at [`17443e2c`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/17443e2c587738892856c2c9ada8d388e1e88dee). See [the positive heat identity Core](../../RequestProject/Jorgenson/ForwardHeatPositiveFunctionIdentityCore.lean), [the raw Mellin scaling Core](../../RequestProject/Jorgenson/ForwardEllipticAreaOneMellinScalingCore.lean) and [the checked-result note](GENERAL_PERIOD_RAW_MELLIN_SCALING_CHECKED_20261014.md). Their two reviewed import-preserving compatibility facades remain explicitly uncompiled. No Gamma division, raw spectral-zeta identity or near-zero continuation follows merely from the two accepted statements.

## Newly checked positive-heat Mellin convergence: published

Focused run `actual31901`, final 2026-10-14 15:05:06 UTC, and ordinary audit5 accepted the five original generic declarations for positive-gap heat decay, positive-heat continuity, the small-time O(t^(-1)) bound, exponential decay at infinity and genuine MellinConvergent on Re(s)>1. All five complete statements and proof bodies are unchanged. The audit reports only propext, Classical.choice and Quot.sound; source-bound reconciliation covered eleven families/154 artifacts. Capture SHA256: `65bf1ed58f348824eb64d2acd64e81a47df52ff993bf1629679f6ffefea8d79d`; independent review SHA256: `822dcfe8bb162af0d1258ea0d5cf69bd779e32dd852e738d6c0c1fbcb7556c23`.

The exact six-file source/facade/audit/note packet was published at [`4d6a1811`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/4d6a18119918e52a9b7593d47ff7c779deda6033). See [the positive Mellin convergence Core](../../RequestProject/Jorgenson/ForwardHeatPositiveMellinConvergenceCore.lean) and [the checked-result note](GENERAL_PERIOD_POSITIVE_MELLIN_CONVERGENCE_CHECKED_20261014.md). The three reviewed import-preserving compatibility facades remain explicitly uncompiled. Applying these generic facts to the already checked actual spectral control does not assume inverse-power summability or a two-term expansion. The generic inverse-power/complex-Dirichlet receiver has now passed the focused validation recorded below.

## Newly checked inverse-power summability and complex Dirichlet series: published

Focused run `actual19269`, final 2026-10-14 16:44:43 UTC, checked the two exact original cores followed by ordinary audit5. The five declarations are `positive_inversePower_summable`, `positiveIndex_countable`, `positive_dirichlet_hasSum`, `positive_complexPower_summable` and `positive_dirichlet_tsum` in `ArithCoh.Jorgenson.ForwardHeatZeta.SpectralControl`. Every audit report uses only propext, Classical.choice and Quot.sound; no sorryAx. All five complete statements and proof bodies are unchanged. The two new families contain 28 artifacts; the retained source-bound prefix contains thirteen families/182 artifacts. Capture SHA256: `bc65acad6129595028cb9b68c5cf03a404805350829b4048f0caf944318aaa0a`; independent review SHA256: `9a9263ef52953a7e5cc249261efabef1dcc6ad2597de8aebf5351db0f4799a37`.

The exact six-file source/facade/audit/note packet was published at [`56e99ef0`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/56e99ef054d85ad07710830db3723274ee0de5e7). See [the inverse-power summability Core](../../RequestProject/Jorgenson/ForwardHeatPositiveDirichletSummabilityCore.lean), [the complex Dirichlet Core](../../RequestProject/Jorgenson/ForwardHeatPositiveMellinDirichletCore.lean) and [the checked-result note](GENERAL_PERIOD_POSITIVE_DIRICHLET_CHECKED_20261014.md). Both reviewed import-preserving compatibility facades remain explicitly uncompiled. Finite heat-sum integral domination proves inverse-power convergence rather than assuming it; the complex positive-index HasSum and tsum equal the Mellin/Gamma value for Re(s)>1. The exact raw-zeta definitions and actual TwoTermExpansion wrapper have now passed the definition-only check below. The remainder-analysis and actual Mellin-remainder differentiability results are checked below. Cutoff reconstruction and the actual scalar raw-zeta/Dirichlet/Mellin equality are now checked below. The genuine near-zero b^s continuation is now checked below; the general eta determinant remains unvalidated.

## Newly checked original raw-zeta definitions and actual heat wrapper: published

Focused run `actual5832`, final 2026-10-14 17:16:05 UTC, checked three exact original-definition cores and ordinary audit5. The five declarations are `TwoTermExpansion`, `twoTermHeatRemainder`, `originalSpinTwoTermExpansion`, `originalSpinMellinRemainder` and `originalEllipticScalarZeta`, in their existing namespaces. Every complete body and original context is preserved. Audit5 reports only propext, Classical.choice and Quot.sound, with no sorryAx. The three new families contain 42 artifacts; source-bound reconciliation covers twenty-one families/294 artifacts. Capture SHA256: `b30a6e1bafa38d2f89ad7d2e580c2d7c89b99891217e8b995cd3cf929886eff7`; independent review SHA256: `87cfca649b685d328353c69bd5b3694d61added1c21bb3b4bb4fd7c34fffbaa0`.

The exact ten-file source/facade/audit/note packet was published at [`60d416f3`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/60d416f31fe8dcc3fd13c6175673dcc206c6f394). See [the original expansion/remainder definitions Core](../../RequestProject/Jorgenson/ForwardHeatTwoTermExpansionRemainderCore.lean), [the actual two-term wrapper Core](../../RequestProject/Jorgenson/ForwardOriginalSpinTwoTermExpansionCore.lean), [the literal scalar raw-zeta definitions Core](../../RequestProject/Jorgenson/ForwardOriginalEllipticScalarZetaDefinitionsCore.lean) and [the checked-result note](GENERAL_PERIOD_RAW_ZETA_DEFINITIONS_CHECKED_20261014.md). All five reviewed import-preserving compatibility facades remain explicitly uncompiled. The actual wrapper uses the proved heat remainder with leading b/(4π), constant 0 and exponent/time 1. This definition-only gate attaches the original globally defined raw-zeta expression; its later remainder-analysis check is recorded below. Cutoff-Mellin reconstruction and positive Dirichlet equality are now checked below.

## Newly checked original heat-Mellin remainder analyticity: published

The generic remainder core passed in focused run `actual36299`; its actual-wrapper stage then failed on the concrete time bound, so the gate stopped before the audit. After the reviewed same-statement repair, run `actual35032` checked only the actual wrapper and ordinary audit7, without rerunning the generic producer. The audit reports the six public generic remainder-analysis declarations and `originalSpinMellinRemainder_differentiableAt`, using only propext, Classical.choice and Quot.sound, with no sorryAx. The private indicator helper is retained in its original generic block and covered transitively. All seven generic declaration bodies and contexts are unchanged. The actual wrapper preserves its complete statement; its split projection was joined and its second `norm_num` explicitly unfolds the existing expansion's time=1 field.

The exact six-file source/facade/audit/note packet was published at [`50f970dd`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/50f970ddc23e7bba6c6d8a79e2e897cd8232eb2c). See [the generic remainder Core](../../RequestProject/Jorgenson/ForwardHeatTwoTermMellinRemainderCore.lean), [the actual differentiability Core](../../RequestProject/Jorgenson/ForwardOriginalSpinMellinRemainderAnalyticCore.lean) and [the checked-result note](GENERAL_PERIOD_RAW_ZETA_REMAINDER_CHECKED_20261014.md). Both reviewed import-preserving compatibility facades remain explicitly uncompiled. The two new families contain 28 artifacts; reconciliation covers 27 families/378 artifacts. Capture SHA256: `09ad77e8208df53c48b05cd98516f671727681b1653915be7e56a5c37f3040dd`; independent review SHA256: `7a2ac0ef13ad5fb5192e42a9fb2942837b24a087d39db6c853d8ea5559bda4f9`.

The checked generic block supplies local integrability, the small-time bound, right-hand-zero power asymptotic, atTop exponential decay, Mellin convergence and differentiability on Re(s)>-E.exponent. For arbitrary real a, b>0 and both spin characteristics, the actual Mellin remainder is differentiable on Re(s)>-1, with the original Ioc cutoff and constructed exponent/time 1. No extra convergence premise is assumed. The separate cutoff reconstruction and actual scalar raw-zeta/Dirichlet/Mellin equality are now checked below. Near-zero complex b^s scaling is now checked below; the eta determinant remains open.

## Newly checked cutoff reconstruction and actual raw scalar Mellin equality: published

Focused run `actual55877` checked the two exact producers followed by ordinary audit4 on the first invocation, with exactly three compiler calls. The four public statements are `originalTwoTermPositiveHeat_mellin_eq`, `originalTwoTermRegularizedZeta_eq_Dirichlet`, `originalEllipticScalarZeta_eq_positiveDirichlet` and `originalScalarZeta_eq_positiveHeatMellin`. Every audit report uses only propext, Classical.choice and Quot.sound; no sorryAx. Three private cutoff/reconstruction helpers remain in their generic owner and are covered transitively. All seven statements and contexts are preserved; six narrowly recorded proof-text normalizations fix rewrite/transitivity direction, projection formatting, the actual time=1 unfolding and goal-safe terminal algebra.

For arbitrary real a, b>0 and complex s with Re(s)>1, the same original raw scalar zeta equals its positive raw-spectrum Dirichlet series and the Mellin transform of the original positive heat divided by Gamma(s). It uses the constructed actual spectral control/expansion, original cutoff 1, leading b/(4*pi), constant 0, exponent/time 1 and zero-cardinality 1. No supplied convergence, expansion or eta-value premise is added. The exact six-file source/facade/audit/note packet was published at [`0cf897f6`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/0cf897f61fc09a8a81985175000444327ba59b45). See [the generic cutoff Core](../../RequestProject/Jorgenson/ForwardHeatTwoTermCutoffMellinDirichletCore.lean), [the actual scalar Mellin Core](../../RequestProject/Jorgenson/ForwardOriginalEllipticScalarZetaMellinCore.lean) and [the checked-result note](GENERAL_PERIOD_RAW_ZETA_CUTOFF_MELLIN_CHECKED_20261014.md). Both reviewed import-preserving facades remain explicitly uncompiled. The two new families contain 28 artifacts; reconciliation covers 30 families/420 artifacts. Capture SHA256: `b75f105287c123a8141f810db402fcf45b73b7880165730f4a4a3b4861b0d416`; independent review SHA256: `18babea91ff20e7b899402e93b3efe3eeb076ac908f17aa3a4e661d389339131`.

This closes the original scalar cutoff/Dirichlet/Mellin attachment in Re(s)>1. The raw-to-completed/auxiliary scaling receiver in that region is now checked below. Genuine complex-neighborhood-zero continuation is now checked below; no general eta determinant, geometric area-one identification or spin/Quillen/family endpoint is claimed.

## Newly checked original raw/auxiliary scalar scaling on Re(s)>1: published

Focused run `actual27382` checked exactly six existing declarations in three producers, then ordinary audit4, on the first invocation with four compiler calls. The public audit targets are `originalScalarZeta_eq_areaOneCompleted`, `originalAreaOneRegularizedZeta_eq_completed`, `originalEllipticRawAreaPowerScaling` and `originalScalarZeta_eq_areaOneZeta_onDirichlet`. The exact auxiliary-zeta definition and completed/regular-part identity are included transitively. All four reports use only propext, Classical.choice and Quot.sound; no sorryAx. Five complete original declaration docs/statements/bodies are byte-exact. The sixth keeps its statement/doc and has a disclosed supported-API positive-real-power repair.

For arbitrary real a, b>0 and complex s with Re(s)>1, the original raw scalar zeta equals b^s times the exact independently constructed auxiliary zeta. The auxiliary definition is (4*pi)^(-s)*(s*Lambda0(s)-1-s/(1-s))/Gamma(s+1), using the actual theta WeakFEPair regular part. No eta value or new convergence/heat premise is imposed. The exact nine-file source/facade/audit/note packet was published at [`542b362f`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/542b362f0337dce6ef4617b13314d1f82909d55b). See [the completed-Mellin Core](../../RequestProject/Jorgenson/ForwardOriginalEllipticCompletedMellinCore.lean), [the auxiliary-zeta Core](../../RequestProject/Jorgenson/ForwardOriginalEllipticAuxiliaryZetaCore.lean), [the raw/auxiliary scaling Core](../../RequestProject/Jorgenson/ForwardOriginalEllipticRawAuxiliaryScalingCore.lean) and [the checked-result note](GENERAL_PERIOD_RAW_AUXILIARY_SCALING_CHECKED_20261014.md). All four reviewed import-preserving facades remain explicitly uncompiled. The three new families contain 42 artifacts; reconciliation covers 63 families/882 artifacts. Capture SHA256: `64097cf7a4cd3e24f5cdc8960ab33a29ee323cf8bb330f479fb4ce972bea59b3`; independent review SHA256: `e2abcac0505da054f6fbd128d2dbed46b00edc68684eb77f596ebafed7ad0cb8`.

The inherited theorem doc's “TRUE metric scaling” is auxiliary analytic normalization only. No geometric area-one operator is established or required. This is a complex Dirichlet-region identity. Its genuine near-zero continuation is now checked below; zero derivatives, the general eta finite part/raw determinant and spin/Quillen/family endpoints remain separate.

## Newly checked original complex-neighborhood-zero scaling: published

Focused retry `actual69716` checked two producers and ordinary audit11, with exactly three compiler calls. It reuses 14 existing declarations from the original finite-part and pole-cleared continuation donors. All 11 theorem reports use only propext, Classical.choice and Quot.sound; no sorryAx. The three definitions are covered transitively. Every original statement and declaration doc is preserved. Seven isolated proof-text deltas affecting five bodies include two final fully typed reciprocal-Gamma compositions; the first failed attempt and all predecessor evidence are retained.

For arbitrary real a and real b with 0<b, `originalScalarZeta_eventuallyEq_scaledAreaAtZero` proves actual equality of the original raw scalar zeta and b^s times the independently constructed auxiliary zeta on a genuine complex neighborhood of zero. Actual raw-remainder and auxiliary-regular-part holomorphy give holomorphic pole-clearers on open, preconnected Re(s)>-1. The previously checked complex Dirichlet-region equality gives agreement near s=2; the complex identity theorem extends it across that half-plane, and s-1 is canceled near zero. No new hypothesis or Gamma-nonzero premise is added.

The exact six-file source/facade/audit/note packet is published with this update. See [the pole-cleared analytic Core](../../RequestProject/Jorgenson/ForwardOriginalEllipticPoleClearedAnalyticCore.lean), [the near-zero scaling Core](../../RequestProject/Jorgenson/ForwardOriginalEllipticNearZeroScalingCore.lean) and [the checked-result note](GENERAL_PERIOD_RAW_NEAR_ZERO_SCALING_CHECKED_20261014.md). Both reviewed import-preserving facades remain explicitly uncompiled. The two new families contain 28 artifacts; reconciliation covers 66 families/924 artifacts. Capture SHA256: `ecc79b734b3e9f406f9a14ed146105811768063abf87d76cc9bdb154e8d4f7f0`; independent review SHA256: `bc1433b32a47d3907e44d9584f531674ff8a4eb331040cdc146c88abec7a25a9`.

This closes the existing continuation entry 1 below. Historical metric-scaling comments mean auxiliary analytic normalization only; no geometric area-one operator is established or required. The actual general finite-part/eta evaluation, zero-derivative computation/transfer and raw determinant remain open, as do spin/Quillen/family endpoints.

## Newly checked original finite part and Gamma-scale derivative: published

The actual independently constructed completed Mellin finite part is Lambda0(1)-1, with a full complex-neighborhood limit at one. The original theta pair is self-dual and its regular part satisfies the actual functional equation. For arbitrary real b>0, the actual scale (pi/b)^(-s)*Gamma(s) has derivative -(log(pi/b)+EulerGamma)/(pi/b) at one and the corresponding real-right slope limit. No eta value or Laurent coefficient is supplied as a premise.

The finite-part Core passed in focused stage general-period-finitepart-scale02-1. After retaining that producer, session 82327 checked the repaired scale Core and ordinary audit8, terminal exit 0 at 2026-10-14 19:46:53 UTC with two compiler calls. All eight theorem reports use only propext, Classical.choice and Quot.sound; no sorryAx. Every original statement/doc/context is preserved. Three initial proof-tail deltas, three joined projections and two later local typing/algebra repairs are explicitly recorded; all failed attempts remain retained. Reconciliation covers 66 families/924 artifacts. Capture SHA256: `a577b68711ab6814759f4261a884cfbb6c21179403a56571356dc3bdaceaed59`; independent review SHA256: `bbd83ae1a8f4d612b234894e9ac876305c385cbd3ea46228faeb1e78f392479b`.

The exact two-Core/audit/facade/note packet is published with this update. See [the checked-result note](GENERAL_PERIOD_FINITE_PART_SCALE_CHECKED_20261014.md). The import-preserving finite-part facade remains explicitly uncompiled; its unmoved Epstein/Kronecker declarations are not newly accepted. This supplies the independent analytic finite-part and Gamma-scale derivative inputs to entry 2 below. Actual general Epstein convergence/row identification/first limit and eta evaluation remain open, followed by entry 3's derivative transfer and original raw determinant. The raw 4*pi^2/b^2 spectrum and actual b^s scaling are unchanged.

## Newly checked original Epstein lattice and simultaneous-negation split: published

The literal original Z-indexed shifted row and general Epstein Z² kernel/series are now checked, together with nonnegativity, origin removal for positive exponent, simultaneous negation and actual positive/zero-row identities. The generic Fubini split uses only (m,n)->(-m,-n), never false separate-axis evenness. The final original row-split statement retains its explicit whole-lattice summability assumption. Unconditional convergence is not claimed.

The row definition passed in stage general-period-epstein-split01-1. Retaining it, session 50156 checked the repaired split Core and ordinary audit7 in two compiler calls, terminal exit 0 at 2026-10-14 20:13:42 UTC. All seven reports use only propext, Classical.choice and Quot.sound; no sorryAx. All ten original statements/docs are preserved, nine bodies byte-exact; the final conditional row-split body has beta reduction, two multiplication congruences and a goal-safe reflexivity close. Reconciliation covers 34 families/476 artifacts. Capture SHA256: `7ddf60a5a9dc2edad897cd60d926258c07b63bfee371d63ced45dd731e6f5257`; independent acceptance-review record SHA256: `955f1b48b26f950bb9a3a1ebdcded4fb05a3d52b5926867daf21ebf350d8ad8d`.

See [the checked-result note](GENERAL_PERIOD_EPSTEIN_SPLIT_CHECKED_20261014.md). Both original integer-shift and Epstein-split compatibility facades remain explicitly uncompiled, preserving all original imports and unmoved bytes. This advances entry 2's original-object row attachment only. Historical snapshot at this publication: actual all-positive-scale shifted-row convergence, whole-lattice absolute summability, unconditional row identification, general eta finite part and raw determinant remained open. The shifted-row convergence prerequisite is closed by the later checked result below. The raw 4*pi^2/b^2 spectrum and actual b^s scaling are unchanged.

## Newly checked original all-positive-scale shifted-row convergence: published

For every r>0 and p>1/2, the original reciprocal-quadratic kernel is integrable and its natural-number half-row is summable; every nonnegative shift of that half-row is summable. Exact negative-half reflection and floor/fract integer translation prove summability of the full original Z-indexed row for every real horizontal shift u. No row convergence or eta value is supplied as a premise.

The half-row producer passed in general-period-shifted-row-convergence03-1. Retaining it, session 54366 checked the integer-shift producer and ordinary audit5 in two compiler calls, terminal exit 0 at 2026-10-14 20:41:49 UTC. All five reports use only propext, Classical.choice and Quot.sound; no sorryAx. All original public statements/docs are preserved. Exact local syntax, binder, direction and checked-owner/API repairs are disclosed, including the byte-exact body of an existing private monotone-integral helper under a unique name; all failures are retained. Reconciliation covers eight families/112 artifacts. Capture SHA256: `c0dbcdc3230d550abea4bad2285d235caa9dd2858721ea3e678419622cb5f8f8`; independent acceptance-review record SHA256: `a92c47571c512a0fbf69059c807737e0c341a53d79b9943fc66723b98f3adfc3`.

See [the checked-result note](GENERAL_PERIOD_SHIFTED_ROW_CONVERGENCE_CHECKED_20261014.md). Three compatibility facades remain explicitly uncompiled, with original imports and unmoved bytes preserved. This closes entry 2's original all-positive-scale shifted-row convergence prerequisite. Historical snapshot at this publication: full Z² absolute summability, the all-scale residual bound and continuum Gamma attachment, unconditional row equality, general eta finite part and original raw determinant remained open. The continuum Gamma attachment is closed by the later checked result below. Raw 4*pi^2/b^2 and actual b^s scaling are unchanged.

## Newly checked actual all-positive-scale continuum Gamma attachment: published

For every r>0 and s>1/2, twice the actual positive-half-line integral of the original reciprocal-quadratic kernel equals r^(1-2*s)*(rowGammaFactor(s)/2). This uses the proved all-scale integrability, exact kernel evenness, actual half-line change of variables and the real-line integral partition, attached to the independently checked full Gamma/Gaussian integral. No convergence premise or eta value is supplied.

Focused session 96709 checked one Core and ordinary audit1 on the first proof attempt, exactly two compiler calls, terminal exit 0 at 2026-10-14 20:50:31 UTC. The report uses only propext, Classical.choice and Quot.sound; no sorryAx. The original statement/context is preserved with two disclosed proof-text normalizations (-0 and the existing local function). Reconciliation covers seven families/98 artifacts. Capture SHA256: `64116a69070f8e0ff0581e7d3234c94313edaebedcd3d160114909528de23360`.

See [the checked-result note](GENERAL_PERIOD_ALL_SCALE_CONTINUUM_CHECKED_20261014.md). The compatibility facade remains explicitly uncompiled and import-preserving. This closes entry 2's actual all-scale continuum Gamma prerequisite. Original all-scale residual bounds, whole-lattice absolute summability, unconditional row equality, general eta finite part and the raw determinant remain open. Raw 4*pi^2/b^2 and actual b^s scaling are unchanged.

## Newly checked summability of every original integer Epstein row: published

For arbitrary real a, b>0 and s>1, every literal original Epstein row indexed by n∈Z is summable, for every transverse integer m. Positive rows use actual shifted-row summability; the zero row uses the checked square p-series; negative rows use simultaneous negation and integer reindexing. No row summability premise or false separate-axis evenness is imposed. This does not prove convergence of the outer m sum.

Focused session 68202 checked the Core and ordinary audit4 on the first proof attempt, two compiler calls, terminal exit 0 at 2026-10-14 21:03:35 UTC. All four reports use only propext, Classical.choice and Quot.sound; no sorryAx. All original statements/docs are preserved; three bodies byte-exact and the fourth changes only Int.negSucc_coe to official Int.negSucc_eq. Reconciliation covers 42 families/588 artifacts. Capture SHA256: `834e6c6338c7f4b085a3889424987eb9ff91b504650804b3f03fcdd024357e77`.

See [the checked-result note](GENERAL_PERIOD_EPSTEIN_ALL_ROWS_CHECKED_20261014.md). The original summability facade remains explicitly uncompiled, preserving every original import and unmoved byte. This closes entry 2's every-row prerequisite. Actual residual bounds and outer-row convergence, whole-lattice absolute summability, unconditional row equality, general eta finite part and original raw determinant remain open. Raw 4*pi^2/b^2 and actual b^s scaling are unchanged.

## Newly checked all-positive-scale fractional-row residual bound: published

For every r>0, p>1/2 and theta in [0,1], the actual fractional shifted row differs from twice its positive half-line continuum integral by at most 2*(1/r^2)^p. This is the actual two-half-lattice row, including theta endpoints, without supplied convergence or eta assumptions. The original sandwich producer is retained; the repaired residual producer and ordinary audit2 passed in session 27494 at 2026-10-14 21:32:52 UTC. Both exact audit reports use only propext, Classical.choice and Quot.sound. Reconciliation covers 8 families / 112 artifacts. Capture SHA256: `1e492eae2c766920ca6690829fa6667106c7c8b3de687586fdac56baa30b0dc6`.

See [the checked-result note](GENERAL_PERIOD_FRACTIONAL_ROW_BOUND_CHECKED_20261014.md). Both affected broad facades remain explicitly uncompiled and preserve original imports and unmoved bytes. Earlier residual-bound-open statements are historical for this fractional-row prerequisite only. Original integer-row attachment and outer convergence, full-lattice summability, unconditional row equality, general eta finite part and raw determinant remain open. This advances existing gap 2 without changing raw 4*pi^2/b^2 or actual b^s scaling.

## Newly checked arbitrary-shift original integer-row residual bound: published

For every r>0, p>1/2 and real shift u, the actual original integer-frequency shifted row differs from twice its positive half-line continuum integral by at most 2*(1/r^2)^p. Integer-periodicity is proved by a Z equivalence, and floor/fract plus the actual summable positive/negative half rows attach the arbitrary shift to the checked fractional-row estimate. No supplied convergence or eta premise is imposed.

Session 15219 checked the core and ordinary audit3 on the first attempt, exactly two compiler calls, terminal exit 0 at 2026-10-14 21:43:28 UTC. All three reports use only propext, Classical.choice and Quot.sound. Reconciliation covers 10 families / 140 artifacts. Capture SHA256: `5ae29e51db58908dd781b410cac430d9f894d2dda97a10a5d036818506a8af6f`.

See [the checked-result note](GENERAL_PERIOD_INTEGER_ROW_BOUND_CHECKED_20261014.md). Both affected broad facades remain explicitly uncompiled and preserve original imports and unmoved bytes. Earlier integer-row-attachment and residual-bound-open statements are historical for this prerequisite. Outer convergence, full-lattice summability, unconditional row equality, general eta finite part and raw determinant remain open. This advances existing gap 2 without changing raw 4*pi^2/b^2 or actual b^s scaling.

## Newly checked original general Epstein full-lattice convergence: published

For arbitrary real a, b>0 and real s>1, the literal original Epstein Z² kernel is summable and its zero-plus-two-positive-row decomposition is unconditional. Actual residual and independently evaluated Gamma-continuum terms give summable positive outer rows with every b factor retained. Negative rows use simultaneous negation and integer reindexing. The accepted every-row theorem and nonnegative-product summability supply genuine full-lattice Fubini without a supplied convergence or eta premise.

Session 74358 supplied the retained majorants producer; session 9529 checked the repaired full-lattice producer and ordinary audit7, terminal exit 0 at 2026-10-14 22:15:15 UTC. All seven reports use only propext, Classical.choice and Quot.sound. Reconciliation covers 48 families / 672 artifacts. Capture SHA256: `e1f3e79ffc8cfdef7d8e9fe6e3fc76fd8c829bdb3b582019674c9d1fff9ef9dc`.

See [the checked-result note](GENERAL_PERIOD_OUTER_SUMMABILITY_CHECKED_20261014.md). All three affected broad facades remain explicitly uncompiled and preserve original imports and unmoved bytes. Earlier outer/full-lattice-convergence and unconditional-row-split-open statements are historical for real s>1. Existing gap 2 still requires the actual general eta finite part and analytic-continuation joins; derivative transfer and raw determinant remain open. Raw 4*pi²/b² and actual b^s scaling are unchanged.

## Newly checked original general Epstein zero and continuum zeta rows

For real s>1, the genuine positive-n half-zero row is zeta(2s); the full two-sided zero row has an additional factor 2. For b>0, every actual positive transverse continuum row scales by b^(1-2s), and their positive-index sum is exactly b^(1-2s)*(rowGammaFactor(s)/2)*zeta(2s-1). Actual kernel integrals and the genuine Gamma quotient are retained. No supplied convergence or eta identity is assumed.

Focused session 92394 checked the original row Core and ordinary audit3, terminal exit 0 at 2026-10-15 03:46:08 UTC. All three reports use only propext, Classical.choice and Quot.sound; no sorryAx. The first failed elaboration attempt stopped before its audit and is preserved. The final repair supplies explicit real-tsum types before complex coercion in three places, without changing mathematical hypotheses or proof bodies. Capture SHA256: `2a613d3dbe0987222c420ff970ef32b09565c424ed7b6c367946ce710dd06b94`.

See [the checked-result note](GENERAL_PERIOD_ROW_ZETA_IDENTIFICATION_CHECKED_20261015.md). The original first-limit compatibility facade remains explicitly uncompiled, preserves every original import and unmoved byte, and adds no new unchecked proof. This closes only gap 2's zero/continuum-row zeta identification prerequisite. The full arbitrary-period row expression, actual eta finite part, auxiliary eta derivative, derivative transfer and raw determinant remain open. The previously checked raw-to-area-one near-zero identity originalScalarZeta_eventuallyEq_scaledAreaAtZero retains its prior checked status. No new analytic continuation is proved here; the remaining original general-Epstein/eta analytic-continuation joins are unvalidated. Raw 4*pi²/b² and actual b^s scaling are unchanged.

## Newly checked actual original Epstein series-to-row-expression identity

For arbitrary real a, b>0 and real s>1, the independent original Z² Epstein series equals originalGeneralEllipticKroneckerRowExpression a b s. The proved actual full-lattice convergence/Fubini split, residual and continuum summability, and checked zero/continuum zeta rows supply the equality. The full zero-row factor 2 and every b scaling factor remain exact; no desired identity, eta value or extra convergence assumption is supplied.

Session 52658 checked one Core and ordinary audit1, terminal exit 0 at 2026-10-15 04:13:45 UTC. The audit uses only propext, Classical.choice and Quot.sound. Three original definition blocks and the complete original theorem statement/hypotheses are unchanged. The narrowly recorded proof repair normalizes the existing transverse-frequency definition/Nat casts and retains real-tsum casts until the accepted zeta rewrites. Capture SHA256: `105aecbb894ab7be840a58a1a93ff2b626db06a5fd4c2616acae231b14efa97a`.

See [the checked-result note](GENERAL_PERIOD_ROW_EXPRESSION_CHECKED_20261015.md). Four import-preserving compatibility facades remain explicitly uncompiled; only their moved declaration is removed, with every unmoved byte preserved. This closes gap 2's full real-half-plane row-expression attachment. The first Kronecker limit, actual general eta finite part, remaining original-Epstein/eta analytic-continuation joins, auxiliary eta derivative, derivative transfer and raw determinant remain open. The specific previously checked originalScalarZeta_eventuallyEq_scaledAreaAtZero identity retains its prior checked status. Raw 4*pi²/b² and actual b^s scaling are unchanged.

## Newly checked actual spectrum-to-Epstein and completed-Mellin attachment

For arbitrary real a, b>0 and real s>1, the actual positive scalar index is equivalent to the punctured Z² lattice, including all negative Fourier modes and removing exactly one harmonic zero. The independently heat-regularized scalar zeta equals (4*pi²/b²)^(-s) times the original Epstein series. The independent area-one completed theta Mellin equals (pi/b)^(-s)*Gamma(s) times that same series. Every normalization factor is retained; no eta identity or desired equality is assumed.

The accepted spectral-index producer/audit3 from session49541 is retained, and receiver-only session71158 passed the completed-Mellin producer/audit2 at 2026-10-15 05:14 UTC. All five reports use only propext, Classical.choice and Quot.sound. Two original definitions and nine theorem statements are unchanged. See [the checked note](GENERAL_PERIOD_EPSTEIN_MELLIN_CHECKED_20261015.md) and [exact receipt](../../verification/jorgenson-general-period-epstein-mellin-20261015/receipt.json). Both owner compatibility facades preserve imports and unmoved bytes and remain explicitly uncompiled.

This closes the actual spectral-index and completed-Mellin attachment in the real convergence region. The actual general eta finite part, first Kronecker limit, remaining Epstein/eta continuation joins, auxiliary eta derivative, derivative transfer and raw determinant remain open. The previously checked originalScalarZeta_eventuallyEq_scaledAreaAtZero identity retains its exact earlier status and b^s scaling. No whole-branch build or new analytic continuation is certified.

## Newly checked scaled pole and all-positive-scale actual row continuity

For every b>0, the actual scaled pole term has right finite part (2*pi/b)*(EulerGamma-log2-logb) after subtraction of (pi/b)/(s-1). For arbitrary real a and b>0, the actual integer-indexed Epstein remainder is continuous at s=1. The proof covers thin tori using the genuine two-exponent 3/4 + 5/4 majorant and the summable C_b/(m+1)^(3/2) outer-row bound. Original kernels, integer signs, continuum subtraction and full-row factor2 are unchanged.

Sessions34973 and99444 passed the scaled-pole and repaired Tannery producers with audits5+4; the successful continuity producer from session76827 is retained. All nine reports use only propext, Classical.choice and Quot.sound. One definition and17 theorem statements are preserved exactly. See [the checked note](GENERAL_PERIOD_POLE_TANNERY_CHECKED_20261015.md) and [exact receipt](../../verification/jorgenson-general-period-pole-tannery-20261015/receipt.json). Three exact-move compatibility facades preserve imports/unmoved bytes and remain explicitly uncompiled.

This establishes the scaled gamma/zeta pole contribution and actual remainder continuity. The remainder's Dedekind eta value, actual general eta finite part, first Kronecker limit, remaining Epstein/eta continuation joins, auxiliary eta derivative, derivative transfer and raw determinant remain open. The prior checked originalScalarZeta_eventuallyEq_scaledAreaAtZero identity and b^s scaling retain their exact earlier status. No new analytic continuation or whole-branch validation is claimed.

## Newly checked actual full integer row at exponent one

For arbitrary real shift u and positive scale r, the actual full real integer-frequency sum at s=1 equals the original paired complex cotangent row. The origin and both signed integer terms are retained; they are not replaced by twice one positive half. The genuine cotangent series evaluates that paired row at u±ir, and twice the actual positive-half-line continuum integral equals pi/r for every r>0.

The cotangent producer from session20932 is retained, and receiver-only session17246 passed the actual real-row attachment with cumulative audit4. All four reports use only standard axioms. Four original definitions and twelve theorem statements are unchanged. See [the checked note](GENERAL_PERIOD_ACTUAL_ROW_AT_ONE_CHECKED_20261015.md) and [exact receipt](../../verification/jorgenson-general-period-actual-row-at-one-20261015/receipt.json). Both exact-move compatibility facades preserve imports and unmoved bytes and remain explicitly uncompiled; their remaining original eta proof bodies retain their prior unvalidated status.

The signed period/nome and actual residual Lambert connection, general eta value, first Kronecker limit, remaining continuation joins and determinant remain separate. The prior checked originalScalarZeta_eventuallyEq_scaledAreaAtZero identity retains its exact earlier status and b^s scaling. No eta value, new analytic continuation or whole-branch validation is claimed.

## Newly checked actual general-period spectral remainder eta endpoint

For every real a and b>0, the actual original integer spectral remainder at s=1 and its limit as real s tends to1 equal `-(4*pi/b)*log(norm(eta(a+i*b)))-pi^2/3`. The genuine signed phase, both transverse signs, and each row's own continuum subtraction are retained. The value follows from the paired cotangent row, independently absolutely summable complex double series and justified Fubini exchange, the actual Dedekind eta logarithmic product including its pi*b/12 prefactor, and the already checked all-positive-scale Tannery theorem. No eta value or desired remainder limit is assumed.

Twelve selected source-bound terminals and five audits (6+2+2+4+4 standard-only reports) passed under the ordinary per-target limits. See [the checked note](GENERAL_PERIOD_ACTUAL_REMAINDER_ETA_CHECKED_20261015.md) and [the exact receipt](../../verification/jorgenson-general-period-actual-remainder-eta-20261015/receipt.json). Six original owners are explicitly uncompiled exact-move compatibility facades, preserving original imports and unmoved bytes. Canonical conjugation notation changes are disclosed rather than described as byte-identical statements.

The full spectral finite part/first Kronecker limit, remaining Epstein/eta continuation join, auxiliary derivative, derivative transfer and raw determinant remain separate. The prior checked originalScalarZeta_eventuallyEq_scaledAreaAtZero and actual b^s scaling are unchanged. No whole-branch build or new analytic-continuation result is certified.

## Newly checked literal general Epstein first Kronecker limit

For every real a and b>0, the actual row-expression finite part and the literal original general Epstein Z² series satisfy, as real s tends to 1 from above,

`E_(a+i*b)(s) - (pi/b)/(s-1) -> (2*pi/b)*(EulerGamma-log2-logb-2*log(norm eta(a+i*b)))`.

The genuine full zero-row pi²/3 cancels the actual remainder's -pi²/3; the continuum pole pi/b and logb scale remain. The Epstein statement follows from the already checked identity of the independent lattice sum with its row expression on s>1. No desired special value or convergence premise is inserted.

Session 1176 passed both original theorems and audit2 under standard bounds. Statements/hypotheses are byte-exact; only typed limit/basepoint and guarded algebra elaboration were repaired. See [the checked note](GENERAL_PERIOD_FIRST_KRONECKER_LIMIT_CHECKED_20261015.md) and [the exact receipt](../../verification/jorgenson-general-period-first-kronecker-20261015/receipt.json). Both exact-move compatibility facades remain explicitly uncompiled. Completed-Mellin eta identification, auxiliary derivative, derivative transfer and raw determinant remain separate. The prior checked near-zero identity and b^s scaling retain their status.

## Newly checked actual completed-Mellin eta finite part

For every real a and b>0, the independently constructed entire regular-part value satisfies

`Lambda0_(a,b)(1)-1 = EulerGamma-log(4*pi)-logb-4*log(norm eta(a+i*b))`.

The checked algebra first subtracts the actual pole with coefficient one. The independently proved literal Epstein first Kronecker limit, true Gamma-scale derivative at one and uniqueness of the complex finite-part limit then identify this existing value; no eta constant is inserted into its definition. The positive-real logarithm identities retain the exact log(4*pi) and minus-logb terms.

Session 75285 passed both checked cores and audit6 under standard per-target bounds. All six theorem statements and the Laurent-constant definition signature are unchanged; the exact definition body is retained. Proof-only preflight normalization is recorded. See [the checked note](GENERAL_PERIOD_COMPLETED_MELLIN_ETA_CHECKED_20261015.md) and [the exact receipt](../../verification/jorgenson-general-period-completed-mellin-eta-20261015/receipt.json). Both original compatibility owners remain explicitly uncompiled, preserving their original imports and every unmoved byte.

The already checked actual near-zero raw/auxiliary identity and b^s scaling remain accepted. General auxiliary-zeta derivative, derivative transfer, raw determinant, geometric area-one metric and spin/Quillen/family endpoints are not supplied by this packet. Earlier sections describing the finite-part eta join as open are historical and superseded by this result.

## Newly checked actual raw scalar eta determinant

For every real a and b>0, the original independently heat-defined raw scalar zeta has derivative

`Z_raw'(0) = -2*logb - 4*log(norm eta(a+i*b))`,

and its original determinant `exp(-Z_raw'(0))` equals `b^2 * norm(eta(a+i*b))^4`.

The auxiliary zero value is -1 and its derivative is -logb-4*log(norm eta). Its actual entire Mellin functional equation, independently checked finite-part eta value and Gamma derivative supply that computation. The retained genuine complex-neighborhood raw/auxiliary equality has the literal b^s factor, whose derivative contributes the second -logb. Eta nonvanishing is derived from its product, rather than assumed.

Sessions 35792, 32999 (retained successful raw producer) and 92383 supply five successful source-bound terminals and audits10+7, all standard-only, under unchanged 180-second/6500-MiB/one-thread caps. The receiver's intermediate failures and exact proof-only repairs are retained. See [the checked note](GENERAL_PERIOD_RAW_SCALAR_DETERMINANT_ETA_CHECKED_20261015.md) and [the receipt](../../verification/jorgenson-general-period-raw-scalar-determinant-20261015/receipt.json). All twenty original declaration statements and three definition bodies are preserved. The three original compatibility owners remain explicitly uncompiled and retain all unmoved bytes and imports, including historical prose and separate spin/cover proofs.

This closes current entry 3. Earlier paragraphs describing the general scalar eta derivative or determinant as open are preserved historical snapshots, superseded only for this exact scalar endpoint. Raw spectral scaling and the previously checked complex continuation remain unchanged. Geometric area-one metric, L² zero-mode normalization, spin/Quillen frames and family determinant lines remain separate.

## Newly checked original signed covering heat direct sum

For every cover kind, real a,b,t with b != 0 and t > 0, the literal full covering heat over all integer pairs equals ordinary scalar heat plus the corresponding nontrivial spin heat. Exact parity equivalences retain both integer signs, x/y half frequencies and the diagonal n-r/2 shear. Actual shifted-heat summability supplies the two branches; no sum value is inserted as a premise. The covering zero frequency remains included.

The three prefix producers passed in session 5195; the minimally repaired Heat producer and cumulative audit14 passed in session 83462. Five successful terminals and fourteen standard-only reports are bound to current source/log hashes, under unchanged 180-second / 6500-MiB / one-thread caps. All twenty-seven original statements and definition bodies are preserved, with one explicit-argument repair in the private parity-tsum proof. Four exact-move compatibility facades preserve original imports and unmoved bytes and remain explicitly uncompiled. See [the checked note](ORIGINAL_SIGNED_COVER_HEAT_CHECKED_20261015.md) and [receipt](../../verification/jorgenson-original-signed-cover-heat-20261015/receipt.json).

The cover/spin zero counts, actual covering expansion and positive-heat cutoff-remainder subtraction are now checked below. Cover Mellin/zeta direct sum, determinant ratio and primitive-period geometric normalization remain separate. This result does not identify physical L2 or intrinsic form metrics, closed Dolbeault/adjoint domains, a canonical frame or a family determinant.

## Newly checked original cover zero counts and cutoff-remainder direct sum

For every original index-two cover, real a, b>0 and t>0, the actual cutoff-subtracted covering heat remainder equals the scalar remainder plus the corresponding nontrivial-spin remainder. The cover/scalar/spin zero counts are exactly 1/1/0, the cutoff remains Ioc 0 1, and the actual covering TwoTermExpansion has derived leading 2*(b/(4*pi)), constant 0, exponent/time 1 and error constant 2*K. The full signed heat identity is used before removing the original zero modes; no Mellin or zeta identity is assumed.

Four separate producer/audit gates passed in sessions 12040, 78478, 23736 and 13792, with eight accepted terminals and twelve standard-only reports (2/7/2/1), under unchanged 180-second / 6500-MiB / one-thread caps. All twelve original statements and the definition body are preserved; eleven complete bodies are exact and the receiver has only the reviewed local expansion/cast/zero simplification before change. The union source closure has eight new source/audit files and 27 existing remote-exact owners. See [the checked note](ORIGINAL_COVER_ZERO_REMAINDER_CHECKED_20261015.md) and [receipt](../../verification/jorgenson-original-cover-zero-remainder-20261015/receipt.json).

All four exact-move compatibility facades preserve original imports and 14 unmoved declarations and remain explicitly uncompiled. The old cover summability proof still contains the coverEigen defect; it and the covering SpectralControl/Mellin route are not validated or repaired by this cut. Cover Mellin convergence, analytic Mellin/zeta direct sum, spin/cover determinant ratio, primitive-period geometric scale, zero-mode norm and canonical frame remain open.

## Next mathematical/validation joins

1. **Closed by the checked publication above:** actual pole-cleared complex continuation on Re(s)>-1 and cancellation on a genuine complex neighborhood of zero, yielding originalScalarZeta_eventuallyEq_scaledAreaAtZero for arbitrary real a and 0<b. This entry retains its original number for traceability; entries 2 and 3 are also now checked below; actual spin geometry and normalization remain entries 4 and 5.
2. **Actual completed-Mellin eta finite part now checked:** the independently constructed entire regular-part value Lambda0(1)-1 equals EulerGamma-log(4*pi)-logb-4*log(norm eta(a+i*b)), for all real a and b>0. Limit uniqueness joins the actual complex finite-part limit to the independently checked real first Kronecker limit, with the true Gamma scale and pole coefficient one. The general auxiliary-zeta derivative, actual raw derivative transfer and raw determinant are now checked in entry 3.
3. **Actual raw scalar eta determinant now checked:** for all real a and b>0, the independently heat-defined raw zeta has derivative -2*logb-4*log(norm eta(a+i*b)) at zero, and its original determinant exp(-deriv at zero) equals b²|eta(a+i*b)|⁴. The auxiliary derivative follows from its actual entire Mellin functional equation, independently identified finite part and Gamma derivative; the retained genuine complex-neighborhood b^s identity contributes the second -logb. No geometric area-one metric, L² zero-mode norm or spin/Quillen frame is supplied.
4. Continue the cover/spin analytic and geometric joins. The full signed heat identity, cover/spin zero counts, actual covering expansion and cutoff-remainder direct sum are now checked above. Cover summability/SpectralControl and Mellin convergence, analytic Mellin/zeta direct sum and determinant ratio still require separate gates. Finish the actual spin geometry: elliptic periods and sign-associated holomorphic lines, cover/quotient L² disintegration, intrinsic C¹/C²/Sobolev Dolbeault operator/domain and Hilbert-adjoint comparison, scalar-versus-4 dbar†dbar scale, canonical Serre/Quillen determinant frame, zero-mode norm and exact 2π factors. Existing authored spin graph/adjoint candidates remain unvalidated except for specifically accepted subresults.
5. **Closed (2026-10-27):** the elliptic a(1)=0 anchor, via Wentworth's Definition 3.2 with Fay's theta norm (see the J10 entry above). The canonical determinant-line frame comparison with Faltings' metric remains part of J15.

**Normalization invariant:** the raw spectrum remains 4π²/b²*((n−a*m)²+(b*m)²). Probability-normalized quotient L² measure does not rescale this differential operator. “Area-one” theta names here describe an auxiliary analytic normalization only.

## Broader unresolved original-paper targets retained

- J11–J13: proper compact nonseparating genus-two analytic family with glued affine/infinity charts, smoothness/genus; integral symplectic A/B marking and genuine cycle integrals/A-normalized periods; exact Fay/plumbing parameter shift; transported even spin characteristic, actual theta comparison and nonvanishing.
- J14–J15: actual compact plumbed scalar/spin closed operators, uniform heat/collar/low-mode and matched zeta-derivative asymptotics; canonical determinant-of-cohomology/theta line and Quillen curvature/Faltings Green-residue-Serre metric comparison in one common frame.
- J16–J17: genus-zero scalar/spin spectrum with genuine spherical multiplicities and zeta derivatives; genus anchors, one-node recurrence and final Theorems 1.2/3.13/7.4/9.2 and DRR/Deligne–Mumford–Quillen assembly from original-object inputs.

## Validation/publication boundary

Historical source candidates for arbitrary-period, spin and compact-family endpoints are not silently upgraded by narrow checks. Exact checked backlog through raw positive heat/Mellin scaling, generic positive-heat Mellin and complex-Dirichlet convergence, the original raw-zeta definitions/actual TwoTermExpansion wrapper, the original heat-Mellin remainder analysis/actual differentiability, and cutoff reconstruction with actual scalar raw-zeta/Dirichlet/Mellin equality are published. Original raw-to-auxiliary scaling on complex Re(s)>1 is now published. Genuine complex-neighborhood-zero continuation is now published. The actual general eta finite part, zero-derivative computation/transfer and raw scalar determinant are now checked in the focused packets above. The exact full signed covering heat identity and actual zero-count/expansion/cutoff-remainder direct sum are now checked above. Remaining cover/spin Mellin convergence, analytic continuations and determinants, canonical-frame and family endpoints retain their separate validation status. Aggregate facade/import compatibility and the whole-branch build are now verified (2026-10-28 sweep above); semantic adequacy of the open endpoints is not. No new proof execution or publication grant is created by this status refresh.
