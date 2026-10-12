# DRR/Mumford critical-path continuation — 2026-10-12 (no Lean compilation)

**Work branch:** `codex/mumford-branch` in `ChangweiZhou/arithmetic-cohomology`. **No new branch**. **No `lean`, `lake build`, Actions workflow, or kernel/axiom audit executed.** All new Lean statements are uncompiled SOURCE CANDIDATES; commit acceptance is not proof-checking.

## Current source changes

1. `RequestProject/Archimedean/OriginalConormalAffineCotangentExact.lean`:
   - `originalAffineKernelDifferential` is on the original extension's scalar-extended kernel `A ⊗[P.Ring] P.ker`, with the generator formula `[f] ↦ 1 ⊗ d f`.
   - `originalAffineKernelDifferential_eq_cotangentComplexBaseChange` compares that map with Mathlib's `KaehlerDifferential.cotangentComplexBaseChange`.
   - `originalAffineKernelDifferential_exact` and `originalAffineKaehlerProjection_surjective` transfer Mathlib exactness from the same presentation.
   - `originalAffineKernelDifferential_injective_of_smooth` uses the existing genuinely smooth splitting, not a new injectivity axiom. `originalAffineKernelDifferential_shortExact_of_smooth` packages the real short-exact affine sequence.
   - **Important boundary:** this is the algebraic affine comparison; it is NOT YET the equality of the original `originalConormalDifferential` SHEAF map and the affine cotangent map on ALL original projective charts. That sheaf comparison and restriction cocycle remain necessary.

2. `RequestProject/Archimedean/ComplexFibreOriginalConormalCotangentExact.lean`:
   - Instantiates the affine conormal map and exactness on each **genuine projective complex-fibre chart** through `complexFibreCoordinatePolynomialExtension C σ i`, whose polynomial evaluation map is actually proved surjective.
   - Provides the original chart generator derivative, exactness at the ambient differential module, and quotient Kähler projection surjectivity; the comparison with the restricted global sheaf differential remains open.

3. `RequestProject/Mumford/WeierstrassIntegralAdjunctionOverlapScalar.lean`:
   - Uses original `yOverlap`, `yZ`, `yZinv` and the already derived derivative coefficients from `WeierstrassOverlapKaehler`.
   - Computes the oriented Z/Y overlap Jacobian scalar `-w^3`, original equation scaling `F=w^3G`, and their **exact** `(-1)(-w^3)(w^3)^{-1}=1` cancellation.
   - Valid over a general commutative ring on the true overlap; no discriminant inverse, no partial-derivative inverse, and no arbitrary dualizing transition unit.
   - **Important boundary:** the scalar identity is not the actual glued isomorphism of the two `tilde` adjunction sheaves on the proper Weierstrass curve. No general-genus global Mumford section is constructed.

These files do not enter the existing broad main/DRR import graph.

## Precise remaining work — ordered, no duplicate abstractions

### 1. Original geometric conormal → global adjunction

**Reuse:** `Archimedean.OriginalConormalDifferentialSections`, `OriginalConormalDifferential`, `OriginalConormalDifferentialComplex`, `ActualAffineConormalSheaf`, `ClosedImmersionIdealQuasicoherent`, `OriginalConormalChartRestriction`, `ExtensionAffineConormal`, `SmoothPresentationCotangentSplitting`, `ComplexFibreCoordinatePolynomialExtension`, and the new `OriginalConormalAffineCotangentExact`.

**Next theorem:** for each ORIGINAL affine ambient chart and its true closed-immersion restriction, identify `(originalConormalDifferential gY i).restrict ...` through `originalClosedConormalAffineTensorIso` and the canonical affine Kähler/tilde comparisons with the explicit map `originalAffineKernelDifferential` of the corresponding original algebra extension. Prove this first on the ORIGINAL kernel generators using `originalConormalDifferential_unit_section` / `originalIdealDifferentialApp`, then by scalar-extension universal properties. Compare on original refinements via `originalConormalChartRestriction`. Only then promote exactness and regular-immersion injectivity to a globally compatible conormal short exact sequence and dualizing adjunction. Do not identify the Kähler sheaf with the integral dualizing sheaf at singular fibres.

### 2. ONE canonical Mumford isomorphism, ONE section, its orders

**Reuse:** `DRR.MumfordCanonicalDivisorRatio.originalCanonicalDivisorRatio`, `Mumford.LocalFiniteNormSquare`, `Mumford.FiniteExteriorBaseChangeNaturality`, `Mumford.CriticalPathLocalGlobal`, `DRR.Noether.MumfordIntegralNodeDescent`, `Mumford.NodeIntrinsicAdjunctionDual`, `Mumford.PlaneSeparateAdjunctionTensorEquiv`, and the new integral overlap scalar.

**Next theorem A:** identify the original divisor quotient determinant ratio
`Q_2^∨ ⊗ Q_1`, **as an integral O_K-line map**, with the native norm-defined Deligne pairing of omega along the same original Cartier divisor. Verify compatibility with actual base change and changes of local norm frame. The free finite-algebra norm-square is a tool, not a substitute for this original global divisor comparison.

**Next theorem B:** prove independence of the chosen canonical divisor/differential and obtain the genuine generic Mumford map, with original `lambda(O)`, original `⟨omega,omega⟩`, and the actual exponent-12/13 normalization (depending on chosen equivalent presentation). Check the actual determinant signs against the existing Serre map. The genus-one Weierstrass integral overlap is only a normalization regression, not this general-genus theorem.

**Next theorem C:** for THAT SAME generic section `μ_K`, compute
`sectionOrd_v(μ_K)=δ_v` at every finite prime from the original localized cotangent/Todd/nodal geometry, including the nonsmooth lci correction. No separately chosen `μ_v`, no premise `hOrders` that is simply the desired theorem.

**Then:** instantiate the existing `CriticalPathLocalGlobal.correctedMumfordTrivialization` with those proved objects and orders; only afterwards specialize the absolute DRR results. Do not claim descent is global Mumford when its crucial order argument is still a hypothesis.

### 3. Actual cohomology, trace, metric, degree

**Reuse:** `Archimedean.ComplexFibreActualCotangentSerreComparison`, `GagaActualSerreFunctional`, `GagaLiteralSerreTrace`, `GagaSerreDualityBridge`, `GagaSerreTranspose`, `GagaDeterminantTransport`, the finite H0/H1 exterior transport, and original Quillen/Deligne metric constructions.

**Next theorem A:** identify the genuine analytic complementary-holomorphic coefficient carrier with analytification of the actual algebraic `omega ⊗ L^{-1}` sheaf (through globally glued canonical adjunction). Prove that the existing *actual* oriented integral of the H1 comparison equals the algebraic Serre residue trace/cup product with the precise `2i` and sign conventions. This supplies `SerreGagaPairingData.naturality` from the original trace, not as an independent structure-field assumption. Establish H0 algebraization/rank identity, and use `GagaSerreTranspose` to derive genuine H1 bijectivity.

**Next theorem B:** transport the ORIGINAL S4/S6 determinant line through those actual H0/H1 equivalences to the analytic harmonic/Dolbeault determinant, including inverse-dual H1 factors. Identify the true Quillen metric and the actual Deligne/Green/singular norm with the SAME canonical Mumford comparison map from (2). A free metric comparison scalar is not acceptable.

**Then:** `DRR.Noether.MumfordIntegralNodeDescent.noether_degree_of_mumford_section_orders` already isolates the infinite-place defect. Prove the actual `hMetric` for the same section so every defect vanishes and apply `noether_degree_of_mumford_section_isometry` to obtain the arithmetic-degree identity. Do not drop the infinite defect before the actual canonical metric comparison is shown.

## Integrity gates

- New commits are source only. No declaration here is promoted to "Lean checked."
- No added `axiom`, `sorry`, standalone target-shaped `MumfordIso`, arbitrary comparison scalar, or theorem that assumes its desired conclusion.
- Keep the import graph narrow; do not consume GitHub Actions minutes; do not change main or DRR branches.
- Mandatory future validation (not run here) is small-import Lean checks, `#print axioms`, and independent inspection of the original sheaf/carrier maps before claiming any of CP1–CP6 closed.
