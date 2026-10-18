# Faltings 1984 — backward proof-dependency bisection (12 October 2026)

Repository: `ChangweiZhou/arithmetic-cohomology`  
Existing branch: `codex/faltings-branch`  
Inspected head: `7b8e267797c9f862a6d1e089acfa435f5b3451f6`  
No new branch, Lean/Lake build, workflow dispatch, or compiler run.

## Method and evidence hierarchy

This is a **static mathematical/source dependency bisection**, not a Lean compiler bisect. For each requested paper-level conclusion, recursively split prerequisites into (a) independently checked constructions, (b) concrete but **unverified** source candidates, and (c) the **first genuinely absent original-geometric morphism/proof**. Stop at the first missing edge rather than substituting a downstream conditional consumer.

- **P — checked**: source-bound earlier compiler/audit receipts for *specific* modules, e.g. `verification/faltings-original-cartier-green-weight-20261011/receipt.json`, `verification/faltings-original-point-dual-overlap-20261012/receipt.json`, and `verification/faltings-intrinsic-offpole-20261012/receipt.json`.
- **U — unverified**: the new Green-dual, first-jet, length-two quotient, and coordinate-cocycle sources from the recent iterations. No matching successful pinned compiler receipt.
- **M — missing geometry**: no demonstrated original-scheme/sheaf/cohomology producer; a conditional theorem, formal universal fixture, Picard-class computation or chosen scalar recurrence does **not** close it.

The existing `RequestProject/Faltings.lean` umbrella does **not** import the new length-two or original Green-dual modules, so a successful check of older roots cannot certify them. The static review cannot establish which tactics elaborate; it must not be advertised as a compiler diagnosis.

## Bisection A: Theorem 1, original admissible Green metric

**A0. Normalized scalar Green kernel, reciprocity, positive smooth Cartier quotient (P)**: `ComplexFibreCartierGreenWeightExistence` and the original Green/dual coordinate receipt lineage.

**A1. Original ideal/dual point fibres, evaluation of the global canonical O(p) section, frame/neighbor overlap independence (P)**: `CartierCanonicalDualPoint`, `CartierCanonicalDualCoordinates`, `SectionCartierPointDualComparison`, `SectionCartierDualOffPole`.

**A2. Specialization of the real global Green regular part to intrinsic O(p) Hermitian fibre norms; positive smooth pole chart and off-pole agreement (U)**: `ComplexFibreOriginalGreenDualMetric`, `ComplexFibreOriginalGreenPoleOffPoleAgreement`, `ComplexFibreOriginalGreenDualPointwiseMetric`.

**FIRST MISSING GEOMETRIC EDGE A3**: construct one actual smooth Hermitian *sheaf/line-bundle metric* on `dual p.val.ker.toModules` (a line on the **complex fibre**, not automatically the base change of an arithmetic line), glued from a near-pole original Cartier frame and the global canonical-section frame on `X_ℂ\{p}`. Prove the cocycle, C∞ squared local weight, and the agreement/uniqueness on the overlap. A pointwise family of `InnerProductSpace.Core` instances is not itself a smooth Hermitian bundle atlas. The original arbitrary-chart metric can then be obtained by sheaf restriction/naturality.

**INDEPENDENT MISSING EDGE A4**: identify the arbitrarily supplied positive smooth area `A` used by the Green solver with the exact Faltings genus-normalized Bergman/Arakelov area. `Theorem1CanonicalBergmanEvaluation` is U and supplies evaluation Parseval, not intrinsic omegaAdj/differential identification, basepoint-freeness for genus>0, total mass 1, or equality with the Green PDE area. Fix the genus-zero/positive-genus hypotheses explicitly.

## Bisection B: Theorem 1, genuine point insertion + theta descent

**B0 (P)**: `DRR.Divisor.arithmeticInsertion` is a genuine *single finite-flat horizontal arithmetic Cartier divisor* integral determinant equivalence with full H1/torsion. Generic `DRR.InsertionMaps.SubmoduleFiltration.square` and `FiltrationTwoTerm.canonicalInsertionMap_filtration` prove algebraic determinant coherence **provided** original two-degree geometric exact squares exist.

**B1 (U)**: locally on the **original complex curve**, first-jet `Γ(W,O)/m_p² ≃ ℂ²`; distinct points `Γ(W,O)/(m_p m_q) ≃ ℂ²`; normalized `T_{z,w}` across collision; the product `(a,b)⋆(c,d)=(ac,ad+bc+(w-z)bd)`; actual local filtration and determinant-one swap; normal form, local parameter cocycle, and diagonal Green/jet residue cancellation. These are specific proof drafts, not kernel-checked theorems.

**REUSABLE P/C infrastructure**: `RequestProject/Mumford/SymmetricSquareChart`, `SymmetricSquareIntegralQuotient`, and `SymmetricSquareIntegralSheaf` provide a **universal formal quadratic chart** `R[s,p,θ]/(θ²-sθ+p)` and its affine associated sheaf/transition normalization. They are **not** the global divisor on the original curve.

**FIRST MISSING EDGE B2 (highest priority)**: produce the actual **universal length-two effective relative Cartier divisor** `D_2 ⊂ X_ℂ × Sym²(X_ℂ)` or the ordered pullback over `X_ℂ×X_ℂ`, with sheaf ideal `I_{D_2}` and an actual **finite-flat rank-two quotient** `O_{D_2}`. Identify its restriction on an original affine chart with the `T_{z,w}` quotient, and glue the `(1,x)` bases through **true affine sheaf restrictions and actual two-point chart transitions**, including collision. The formal symmetric-square fixture reduces coordinate algebra, but the original curve/parameter/base-change comparison is absent.

**NEXT MISSING EDGE B3**: for an **arbitrary original invertible sheaf L** (not only `O_X`), construct `0→L(-D_2)→L→L|_{D_2}→0` and the two one-point intermediate sequences. Lift into the *actual* S6/Čech two-term determinant complexes in degrees 0 and 1 with their connecting morphisms, produce both geometric filtration squares, and apply existing `canonicalInsertionMap_filtration`. Local degree-zero scalar/sheaf quotient diagrams alone do not prove this.

**SEPARATE BRIDGE B4**: compare these *complex geometric point insertions* with `DRR.Divisor.arithmeticInsertion` for **actual arithmetic finite-flat horizontal E**, using precise base change and determinant/cohomology comparison. Arbitrary `p∈X(ℂ)` need not descend to any arithmetic horizontal line/divisor; such a descent may not be silently assumed. Prove compatibility of original maps, H1/torsion and graded signs, and the local quotient Green metric. The current `Theorem1OriginalGreenFrameInsertion` is a scalar-frame recurrence and not this map-level comparison.

**NEXT MISSING EDGE B5**: from B3/B4, prove genuine adjacent-swap, cancellation and presentation independence of Faltings's recursively transported determinant norm; then the original **Abel–Jacobi/theta determinant line isomorphism**, its geometric curvature comparison, and descent to actual isometric holomorphic line bundles. `Theorem1ThetaCurvatureAlgebra` supplies only the numerical identity, not the theta geometry.

**Optional cross-paper edge**: actual GAGA dual-H0, algebraic Serre trace/cup-product naturality and original determinant/integrated H0-H1 or Quillen comparison are still conditional in `Theorem1ActualAnalyticSerreGaga`. This cross-comparison is useful for DRR/Jorgenson, but equality with a spectral metric is **not** a prerequisite to the Faltings-first recursive RR construction.

## Bisection C: Theorem 3, actual arithmetic Riemann–Roch

**C0 (P or conditional)**: `RRVariation` supplies the quadratic variation algebra; `NoetherToRRReverse.rr_of_three_local_insertion_rules_global` derives the endpoint *if* three genuine insertion rules and a divisor decomposition are provided. It does not construct them.

**FIRST independent missing edges**:
1. **Horizontal**: B3/B4/B5 and exact finite-flat original quotient norm/adjunction → actual arithmetic `χ(L+H)-χ(L)` increment.
2. **Vertical**: `ForwardVerticalTensorKernel.originalAffineVerticalTensor_ker` and `ForwardVerticalStalkQuotientComparison` are U; the first geometric leaf is `originalHorizontalVertical_kernelBaseChangeCondition`, identifying the actual closed fibre `E_v` stalk kernel with the image of the vertical ideal under the original E-in-X stalk map. Its Artinian length calculation is otherwise conditional. Afterward still need vertical *component* cohomology, finite-field RR, adjunction and multiplicities.
3. **Infinite**: compare actual determinant norm scaling with the original Arakelov infinite fibre intersection convention and ordinary complex curve RR.
4. **Generation**: actual original Arakelov divisor is generated by finite horizontal, vertical and archimedean steps **modulo real principal relations**, and the recursive metric/χ is invariant under those relations.

Theorem 3's identity with **χ(O)** as its base constant does **not** require first proving the full Noether Theorem 6. Noether only identifies χ(O) with further geometric invariants.

## Bisection D: Noether (Theorems 6–7)

**D0 (P)**: local actual node `Ω→ω` cotangent cokernel/determinant thickness-residue degree, and generic lattice/order descent ledgers.

**D1 (U)**: intervening work on `codex/mumford-branch` includes original intrinsic conormal/top-Ext and arithmetic S6 H1/trace comparisons, with newer source-only modules. The branch's 12 October documents explicitly do **not** claim general intrinsic Grothendieck relative duality, canonical global Mumford isomorphism or its analytic metric.

**FIRST MISSING EDGE D2**: identify embedded conormal/top-Ext adjunction with the intrinsic relative dualizing complex and **its actual trace** on the original singular/LCI arithmetic surface, independent of projective embedding.

**NEXT MISSING D3**: construct ONE global canonical generic Mumford section on the original integral determinant and native Deligne lines and compute finite-prime orders of **that same section** from the original nodal/LCI cotangent complexes. Then integral descent; local node length is insufficient.

**NEXT MISSING D4**: identify the same section's archimedean norm with the original Quillen/Deligne/Faltings δ invariant (precise constants), then use the actual Noether metric degree ledger. The existing `NoetherReverse` still has explicit `hIntegral`, `hNorm`, `hChiOmega`, and `hOmegaSquare` premises. Genus-one elliptic/discriminant formula adds global Weierstrass and η normalization.

## Bisection E: arithmetic divisor Dirichlet zeta (Theorems 8–9)

**E0 (P)**: genuine original integral `H⁰ = HR(baseHom C.f,L,0)`, finiteness/torsion freedom, unit-orbit quotient and Čech equivalence, plus local shell/packing/Dirichlet-unit/number-field ideal-class arithmetic.

**FIRST MISSING E1**: bijection, on the ORIGINAL arithmetic surface, between the allowed effective Cartier divisors (with the specified exceptional vertical corrections) and nonzero original `H⁰(L)` sections modulo **actual integral units**. The already constructed cyclic-submodule quotient is not an effective-divisor classification.

**PARALLEL MISSING E2**: attach the original Green/integrated L² norm to that integral section lattice, derive true covariance, and prove the **fixed-class unit-reduced Green series positive pole with exact coefficient**, using non-diagonal Fourier duality/Poisson and covolume rather than extrapolating the rank-one ideal-class pole.

**NEXT MISSING E3**: actual arithmetic class quotient and representative decomposition, original global uniform Hodge/Jensen/coercive estimate, exact dyadic orbit shells, and classwise Gaussian summability. `DivisorZetaGlobalPoleFromPacking.global_positive_divisor_pole_of_uniform_section_packing` still explicitly assumes `hShellCount`, `hEpstein`, `hClassByShells`, `hClassLimit`, `hClassGaussian`, etc., rather than deriving all of them from the original curve.

**Theorem 9** independently adds real cover/divisor lifts, projection formula, Riemann–Hurwitz, geometric bad-image dimension saving, and reducible-divisor estimates; scalar pole-gap inequalities do not supply them.

## Remaining original paper endpoints beyond T1/T3/T6/T8

- **Theorem 2 / RR effectiveness**: true determinant-normalized L² unit-ball Haar volume, actual theta/Green smoothing bounds, small-energy limit, original section lattice/Minkowski.
- **Theorems 4–5**: actual vertical component intersection matrix and radical; theta/Picard/Néron–Tate height metric; effective section adjunction, positivity and descent.
- **Theorem 7**: original genus-one discriminant/Hodge geometry and exact η/δ/Green normalization.
- **Theorem 9**: cover geometry and quantitative bad-image estimates described above.

## Minimal actionable frontier and work ordering

**First unblock the Theorem 1 and hence horizontal RR chain:**

```
[P receipts] original Green + point-dual section + original arithmetic insertion
    ↓
[U] Green dual pointwise/pole agreement; local T_{z,w} quotient algebra/jet and cocycles
    ↓  static source-typecheck first, WHEN authorized
[M1] actual finite-flat length-two divisor sheaf on original complex family
    ↓
[M2] twisted L quotient + two-degree original Cech/Serre determinant insertion squares
    ↓
[M3] original arithmetic horizontal base-change + true Green quotient metric
    ↓
[M4] adjacent-swap, recursive norm independence, theta/Abel–Jacobi curvature/descent
    ↓
[M5] horizontal RR increment
```

In parallel, the *smallest independent* vertical leaf is the original finite-fibre **stalk kernel base-change** identity above. Canonical Arakelov area and the pointwise-to-smooth O(p) metric are separate analytic prerequisites. Do not start by reproving an existing scalar Green calculation, generic tensor determinant lemma, formal quadratic symmetric-square algebra, or arithmetic H0 finiteness.

**Publication acceptance:** all newly authored Faltings Green/length-two sources remain U until exact-source pinned Lean checks; no compilation occurred in this audit. No implication of mathematical error in Faltings's original 1984 article is intended—these are gaps in the repository's formalization.
