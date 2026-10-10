# DRR on `main`: open and problematic items

Scan of `main` at `a3b00ad` (2026-10-10).

**Scope.** This file lists only:

- items that are not complete;
- items whose statement, modelling or evidence has a problem.

Completed components are left out, for example:

- H⁰/H¹ finiteness;
- the determinant calculus;
- Serre symmetry at a fixed embedding;
- the degree-0 heat expansion, zeta function and det′Δ⁰;
- the positive degree-0/degree-1 eigenspace isometry;
- finite harmonic H¹;
- the local node-defect length.

For a partly complete component, only the missing part is listed. Signatures were checked on `origin/main`.

**Target** (`docs/DRR_STAGE1_CONSTITUTION.md`). For a regular projective flat arithmetic surface π : X → Spec 𝓞_K and an invertible L:

  λ_π(L)^{12} ≃ O(Δ_π) ⊗ ⟨ω,ω⟩ ⊗ ⟨L, L⊗ω^{-1}⟩^{6},

together with the metrized version: an isometry up to a universal constant, which gives Noether's formula for L = O.

---

## 1. Open: integral DRR

| Id | Missing statement | What `main` has instead |
|---|---|---|
| I1 | CUBE (biadditivity of the cross-effect) for **every** L. This needs either a `HorizontalPresentation` for every L or insertion of vertical divisors. | `cube_of_horizontalPresentation (hL : HorizontalPresentation C L)` (`DRR/HorizontalCube/Word.lean`). The structure is `{ word : List (HorizontalStep C); iso : (wordLine C word).sheaf ≅ L.sheaf }`, and nothing constructs it for general L. |
| I2 | VAR1 and VAR2 for every L, as **canonical isomorphisms** | Class level only, and only for horizontally presented L: `relativeRR_of_horizontalPresentation` and `absoluteRR_of_horizontalPresentation_of_mumford` (`DRR/HorizontalCube/RelativeRR.lean`); `absoluteRR_up/down_of_mumford` (`HorizontalIteration/AbsoluteReduction.lean`). |
| I3 | Base twist: Det(M ⊗ N) = Det(M)·N^{⊗r}, and invariance of the torsion term | No endpoint. `modDet_tensor_mul` is norm multiplicativity, not this. |
| I4 | ω_π and Serre symmetry **independent of the embedding**; Serre normalization beyond ℙ¹; regular ⇒ local complete intersection | `omegaAdj C` = det N ⊗ i*ω_{ℙᴺ}. Its docstring says embedding independence is not asserted. `SERRE_lambda` holds at the chosen embedding only. The normalization is checked only for ℙ¹ (`p1CanonicalSerreLambda_harmonic_normalization`). `LCIProjectiveFlatRelativeCurve` carries a supplied `RegularImmersionAtlas`. |
| I5 | The Deligne pairing ⟨L,M⟩ for **arbitrary** L, M, identified with the cross-effect, with bilinearity and symmetry | `crossEffect_eq_normLine` covers finite flat horizontal divisors only. `PairingMaps/*` are abstract maps built from supplied `IntegralModel` exact rows. `DelignePairing.identification` assumes `hsym` (see P3). |
| I6 | Globalizing MUM-loc: gluing the node charts into the surface's cotangent complex, and the identity Δ_π = localized c₂(T_π) with its multiplicities | Local algebra only (`Mumford/NodeCotangentDefect`, `SemistableBookkeeping`). Identifying a given semistable fibre with these models is not formalized. |
| I7 | **MUM-glob:** λ(O)^{12} ≃ ⟨ω,ω⟩ ⊗ O(Δ_π), as a canonical trivialization of λ^{12} ⊗ ⟨ω,ω⟩^{-1} ⊗ O(−Δ_π) compatible with base change, including the canonical identification on the generic fibre (constitution, decision 4) | Every endpoint takes the conclusion's content as data. See the list below the table. |
| I8 | Mumford's λ₂ ≃ λ^{13} ⊗ O(−Δ) for the actual curve | `mumford_m4_comparison` is near-definitional (see P4). |

**Conditional endpoints for I7:**

- `absoluteRR_*_of_mumford` take `hmum : (unitLine C).lambda ^ 12 = kappa * delta`, with κ, δ arbitrary.
- `mumford_generic_section_descent` (`Mumford/GlobalMumford`) needs a supplied generic section μ.
- `MumfordFiniteOrder` needs `MumfordPoweredData`.
- `MUM_glob_conditional` (`Moduli/MumfordRigidity.lean:147`) needs `MumfordData`, a trivialization `τ_can`, and `hunits : ∀ u : Rˣ, u = 1 ∨ u = −1`.
- `global_mumford_canonical` needs `MumfordDictionary`, `MumfordTwoPrimary` and `OddMumfordDatum`.
- `Moduli/DetCohomology` needs `DetCohomologyInput`, with `CechResolutionExists` and `DetCohomologyBaseChange` as named Props.
- `WeierstrassScheme.weierstrassStableFamily` takes H2–H6 as variables, and `StabilityPredicate.IsStable` is an arbitrary Prop.

---

## 2. Open: metrized DRR

| Id | Missing statement | What `main` has instead |
|---|---|---|
| M1 | Spectral completeness in degree one, a degree-one heat trace and zeta function, and **det′Δ¹ = det′Δ⁰** | The eigenspace isometry `complexFibreIntegratedPositiveDegreeEigenspaceIsometry` and finite harmonic H¹. The full degree-one basis is a draft on `codex/drr-spectral-determinant-line-bridge-20261010`, not on `main`. |
| M2 | Determinant scaling for the **actual** operator under area scaling | `constructedZetaDeterminant_ratio_scaling` assumes `hscale : ∀ i, scaledEigenvalue i = c * eigenvalue i` and a second `SpectralControl`/`TwoTermExpansion`. `ComplexFibreAreaScalingEnergy` proves only that pairings and energies scale. The spectrum for c·A is not related to the original. |
| M3 | **The Quillen metric on an actual determinant line**, with a fixed sign convention | Not built. `zetaScaledNorm` rescales a real number. `QuillenMetricData` (`GagaComparison.lean`) is an arbitrary norm on `AnalyticDetLine : Type := ℂ`. `quillenMetrizedLine l2 logT` takes a free `logT`. `FiniteHermitian/DeterminantLine` is not imported by any archimedean file. See P1. |
| M4 | GAGA: surjectivity on H⁰ and the isomorphism on H¹ | The maps and injectivity on H⁰ (`m5GagaComparisonMap_injective`) are proved. The rest is `GagaComparisonData { hL; surjH0; injH1; surjH1 }`, never instantiated. `M5GagaRR` is conditional on the fields of `CurveRRData`. |
| M5 | Identification of the integral lattice (S6) with the analytic determinant line | Named input `IntegralDetData { latNorm; …; ident }`. No archimedean file imports SerreLambda, DRR or Lattice. |
| M6 | The anomaly formula (Bott–Chern / Polyakov) | Named inputs `MetricVariation { bottChern; anomaly_eq }` and `AnalyticDetLineData.anomaly_relation`. `Lattice/QuillenNoGo.lean` uses the formula as a definition inside a model. |
| M7 | The Arakelov Green function of the actual Laplacian, the Arakelov metric on ω, and the Deligne metric on ⟨L,M⟩ | Named input `ArakelovGreenSpectralDataExists` (`M5GreenConstruction`). In `ScalarGreenOperatorCore`, G is an arbitrary compact, symmetric, positive operator not tied to Δ_Ar. `M5MetrizedDelignePairing.genNorm` is arbitrary. The discharge `scalarGreenSpectralDataExists_of_core` claimed in commit `67391bd` (on `muse-branch`) does not exist on `main`. |
| M8 | The normalized isometry with its universal constant, and Noether's formula 12h = W + Δ + δ_F − 4g·log 2π | `arithmeticDRR_isometry` and `totalDefect_constants` (`DRR/ArithmeticDRRIsometry_Lemma3`) take `MetrizedDRRInput` (see P2). ζ′(−1) is a free real number. The offset a_old(0) = −a_Add(0) + 4·log 2π between the 2008 paper and the Addendum is unresolved. Faltings 1984, p. 411 is unverified (`docs/DRR/CONSTANT_LEDGER_PRIMARY_SOURCES_2026-10-10.md`). |
| M9 | Linking the degeneration analysis to actual fibres | `RequestProject/Faltings/**` proves graph and real-variable lemmas only, connected to no archimedean or DRR object. The Wentworth Galerkin energy (`44e405a`) and annulus ℓ¹ bounds are finite or model versions. Still missing: the geometric E_R(ε), positivity of the actual Dirichlet-to-Neumann operator, and the trace-ideal determinant. |

---

## 3. Problematic: modelling and evidence

| Id | Problem | Where | What to do |
|---|---|---|---|
| P1 | **Sign of the Quillen correction is not fixed.** `zetaScaledNorm Z n = n · exp(zetaLogNormCorrection Z)` with `zetaLogNormCorrection = −Re ζ′(0)/2`, so the factor is (det′Δ)^{+1/2}. `QuillenAnalyticData` has `hQ = hL2 − logDet`, with no factor ½. On λ = det H⁰ ⊗ (det H¹)^{−1}, only ‖·‖_{L²}·(det′Δ)^{−1/2} gives a scaling exponent independent of h⁰ (it is (1−g)/6 + deg L/4; third Parshin record, §2.7). | `Archimedean/ComplexFibreMinimalHeatZetaInterface.lean:119–124`; `DeligneConstantMetric_Lemma3` | Fix the line (λ or λ^∨) and the sign in one definition. Add the h⁰-independence check as a regression. |
| P2 | **`MetrizedDRRInput` sets a fibre-dependent quantity equal to a constant.** The field `anomaly_ag : anomaly = NC.a_g`, where `anomaly` is the Quillen-to-L² defect (`anomaly_eq : m5NormDefect lamQuillen lamL2 1 = anomaly`). That defect depends on det′Δ of the fibre; a(g) is universal. Actual families cannot satisfy the structure. | `DRR/ArithmeticDRRIsometry_Lemma2.lean:37–47` | Move a(g) to the Deligne isometry (λ_Q^{12} versus the Deligne pairing with Arakelov metrics). Keep the Quillen/L² defect as the fibre function ½·log det′Δ. |
| P3 | **`DelignePairing.identification` is proved by its hypothesis.** It takes `hsym : spanSingleton (L.sec * M.sec) = (pairingLattice4 …).ideal`; the docstring says the remaining geometry is "isolated in the named hypothesis `hsym`". | `Mumford/DelignePairingGeom.lean` | Count it as I5, not as a pairing construction. |
| P4 | **`mumford_m4_comparison` is near-definitional.** Its proof rewrites by `comparison_omega_sq_exact` (assuming `SerreLatticeData I0 Iω`) and the definitions `mumfordDifference`, `pairingLattice`. Here ⟨ω,ω⟩ is *defined* as the cross-effect of I2, I0, Iω. | `Mumford/MumfordFiniteOrder.lean:138` | Count it as I8; it is not Mumford's isomorphism. |
| P5 | **The Mumford normalization in VAR2 is a bare equation between arbitrary classes.** `hmum : λ(O)^12 = kappa * delta`, with κ, δ in Pic(𝓞_K) not identified with ⟨ω,ω⟩ or O(Δ); `cross` is not identified with the Deligne pairing. | `DRR/HorizontalCube/RelativeRR.lean:127`; `HorizontalIteration/AbsoluteReduction.lean` | Replace κ, δ by the geometric classes once I5–I7 exist. |
| P6 | **`relative_drr` is abstract and never applied to the actual λ.** It takes the Props `hq` and `hS`; its only consumers are `quad_zsmul_degree` and `MumZero`. | `Lattice/DeligneRR.lean` | Either instantiate it with `curveLambda` or mark it as abstract. |
| P7 | **Evidence gaps.** No focused-check or receipt in `docs/` for: `Moduli/*`, `MumfordFiniteOrder`, `IntegralLinesOmegaSq`, `DelignePairingGeom`, `WeierstrassDiscriminant` (commit messages only; `269d4ea` is "WIP"), and `MumfordGlue*`, `MumfordTwoTorsion*` (from the Muse selection). The Faltings modules passed CI on their branch, but no receipt is stored on `main` and `RequestProject/Faltings/Audit.lean` still says "not executed". Analytic receipts are focused, per-module checks; axiom reports cover generic endpoints, not the geometric dependency closure. | `docs/verification/*`, `docs/DRR/provenance/*` | Add focused checks with axiom traversal for these modules before they are cited. |
| P8 | **Out-of-date documents on `main`.** `README.md` (1 Oct) says the proper-curve endpoint "still assumes finiteness of H⁰ and H¹". `docs/S4_C7_CHECKPOINT4.md` (2 Oct) records `arithmeticCurve_H0_finite`/`_H1_finite` with no such hypothesis. `docs/DRR_PROOF_ARCHITECTURE.md` and `docs/DRR_DETERMINANT_API_AUDIT.md` say "Nothing here is compiled" and predate the layer-A–D checks. | `README.md`, `docs/DRR_PROOF_ARCHITECTURE.md`, `docs/DRR_DETERMINANT_API_AUDIT.md` | Update the status lines. |

---

## 4. DRR outputs used by the Parshin records, and which items block them

| Output | Used in | Blocked by |
|---|---|---|
| Noether: 12h_F = W + Δ + δ_F − 12·log 2π (genus 3) | the W and h formulas; targets (T) and (B) | I6, I7, M1, M3–M8 (and P1, P2) |
| Gate D: K = ⟨ω,ω⟩ ≅ λ₂ ⊗ λ^{-1} on the actual model | the Petri section j_ν, Ξ, the Picard direct section | I5 for L = ω (ω has no horizontal presentation on `main`); integral vanishing of H¹(ω²); I4 (ω depends on the embedding) |
| Mumford λ₂ ≃ λ^{13} ⊗ O(−Δ) | Ξ = j_ν ⊗ 1_Δ ∈ λ^9 | I7, I8 (and P4) |

---

## 5. Dependency order for closing

1. **I4** (ω_π and Serre independent of the embedding) and **I1** (presentation of every L, or vertical insertion). Together these give CUBE, and **I2** at class level.
2. **I5** (the Deligne pairing for arbitrary L). This also gives gate D at the integral level, once H¹(ω²) = 0 is proved.
3. **I6** (node gluing; Δ = localized c₂), then **I7/I8** (MUM-glob and the λ₂ comparison).
4. **I2** and **I3** at the level of isomorphisms.
5. **M1** (degree one), then **M3** (Quillen metric; fix **P1** first), **M4** (GAGA), **M5** (lattice link).
6. **M7** (Arakelov Green function and metrics), then **M6** (anomaly).
7. **M8** (normalized isometry; fix **P2** first). With M2, this yields Noether's formula with its constant.
