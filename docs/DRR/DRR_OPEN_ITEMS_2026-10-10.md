# DRR on `main`: open and problematic items

**Scan point (11 Oct 2026).**

| Branch | Commit | Role in this list |
|---|---|---|
| `main` | `123b6877` | main source |
| `codex/faltings-branch` | `e20e777d` | M7 |
| `codex/wentworth-branch` | `989c515b` | M9 |
| `codex/drr-branch` | `e921b52c` | P11 |
| `codex/mumford-branch` | `19840b75` | no DRR-specific content |

Earlier scan points of `main` were `a3b00ad`, `58c2c69` and `e40dd3c`. Each item's history is in the "Since `e40dd3c`" column and in §6.

**Method.** The source was read; nothing was compiled here.

**Evidence status.**
- Every commit on `main` since `4b5b76a5` is `[skip ci]`. GitHub Actions shows no workflow runs on `main`, and the last full-repository build is at `c7eef98`.
- The new modules have focused local receipts only.
- The new work on `faltings-branch` and `wentworth-branch` is not on `main`.

**Scope.** This file lists only:

- items that are not complete;
- items whose statement, modelling or evidence has a problem.

Completed components are left out. For a partly complete component, only the missing part is listed.

**Target** (`docs/DRR_STAGE1_CONSTITUTION.md`). For a regular projective flat arithmetic surface π : X → Spec 𝓞_K and an invertible L:

  λ_π(L)^{12} ≃ O(Δ_π) ⊗ ⟨ω,ω⟩ ⊗ ⟨L, L⊗ω^{-1}⟩^{6},

together with the metrized version: an isometry up to a universal constant, which gives Noether's formula for L = O.

**Count.**
- 8 integral items; I7 has 7 open steps.
- 8 metrized items. M2 is closed; M1, M3, M4, M6 and M7 are reduced.
- 6 modelling problems on `main` (P3, P4, P5, P6, P9, P10), plus P11 on `codex/drr-branch`.
- Closed: P1, P2, P7, P8 and M2.

---

## 1. Open: integral DRR

None of these items changed since `e40dd3c`. Main's `Moduli`, `Lattice`, `HorizontalCube` and `RelativeCanonical` directories are unchanged since `066be9b`.

| Id | Missing statement | What `main` has instead |
|---|---|---|
| I1 | CUBE (biadditivity of the cross-effect) for **every** L: insertion of a vertical divisor, or a `HorizontalPresentation` for every L | `cube_of_horizontalPresentation (hL : HorizontalPresentation C L)` (`DRR/HorizontalCube/Word.lean:99`). Nothing constructs `HorizontalPresentation` for general L. |
| I2 | VAR1 and VAR2 for every L, as **canonical isomorphisms** | Class level only: `RelativeRR.lean:63,127` and `AbsoluteReduction.lean:31,47` |
| I3 | Base twist Det(M ⊗ N) = Det(M)·N^{⊗r} | Only `modDet_tensor_mul` (`Divisor/NormMultiplicative.lean:102`), which is norm multiplicativity |
| I4 | ω_π and Serre symmetry **independent of the embedding**; Serre normalization beyond ℙ¹ | `omegaAdj` (`RelativeCanonical/ArithmeticDeterminantLines.lean:55`), whose docstring says an intrinsic comparison is still required. `SERRE_lambda` holds at the chosen embedding. On drr-branch, `unitSerreLambdaEquiv` composes the same embedding-dependent map. |
| I5 | The Deligne pairing ⟨L,M⟩ for **arbitrary** L, M | `crossEffect_eq_normLine` (`Divisor/NormLine.lean:124`) covers finite flat horizontal divisors only. `DelignePairing.identification` is proved by `hsym` (P3). |
| I6 | Node-chart gluing; Δ_π = localized c₂(T_π) | Local algebra only (`NodeCotangentDefect`, `SemistableBookkeeping`) |
| **I7** | **MUM-glob:** λ(O)^{12} ≃ ⟨ω,ω⟩ ⊗ O(Δ_π), canonical and compatible with base change | Mumford's product and symmetric-square route (`Mumford/*`). The proved steps are listed below. New since `066be9b`: `Mumford/CriticalPathLocalGlobal.lean`, `correctedMumfordTrivialization`, which consumes a supplied μ and `hOrders : ∀ v, sectionOrd … μ = δ v`. That is the finite-place content of (f)/(g) supplied as a hypothesis. |
| I8 | Mumford's λ₂ ≃ λ^{13} ⊗ O(−Δ) for the actual curve | `mumford_m4_comparison` is near-definitional (P4) |

**I7: proved.**
- The product Čech complex computes sheaf cohomology.
- Finite surface models for H⁰, H¹, H², with integral lattices.
- Determinant transport is homotopy invariant.
- Symmetric-square charts and cocycles, without inverting 2.
- The affine diagonal is a closed immersion.
- Plane-curve adjunction.
- The factor-swap morphism.

**I7: open.**
- (a) Global gluing and descent of the symmetric-square determinant.
- (b) Common restriction models; independence of the determinant model.
- (c) Normalization of graded identity and composition.
- (d) Equivariance of the factor swap on the signed total complex.
- (e) The diagonal is Cartier for an arbitrary smooth curve.
- (f) The isomorphism λ^{12} ≅ ⟨ω,ω⟩ ⊗ O(Δ).
- (g) Integral and boundary extension across singular fibres.

**Conditional endpoints for I7.** Each of these takes the content of its conclusion as data:
- `absoluteRR_*_of_mumford` (`hmum`, with κ and δ free);
- `MumfordAbsoluteBridge` (κ and δ free; P5);
- `mumford_generic_section_descent` and `correctedMumfordTrivialization` (μ and `hOrders` supplied);
- `MumfordFiniteOrder` (`MumfordPoweredData`);
- `MUM_glob_conditional` (P10);
- `global_mumford_canonical` (`MumfordDictionary`; P9);
- on drr-branch: `MumfordS4Normalization:111` and `MumfordS4FractionBridge:122` (`MumfordDictionary`, free κ and δ, `hqiso`, `hIdeal`).

---

## 2. Open: metrized DRR

| Id | Missing statement | What exists now | Since `e40dd3c` |
|---|---|---|---|
| M1 | Degree-one geometric heat semigroup and its operator trace | Degree-one Hilbert basis, spectrum and zero eigenspace; positive-series equality with degree zero; a trace ledger. ζ₁ := ζ₀ is set through series equalities (`…FullOneSpectralZeta.lean:106,116,128`). `FullOneTraceLedger.lean:67` is a numerical sum, not Tr(exp(−tTT*)). | Unchanged. Needed only if the Quillen metric is to be stated through operator traces. |
| M2 | — | **Closed.** `complexFibreAreaScale_actual_zetaDeterminant_ratio` (`…ActualMellinDeterminant.lean:58`) gives det′(cA)/det′(A) = (c⁻¹)^{E₀.constantTerm − #zero modes} for the actual operator, without `hscale`. Heat conjugacy: `…ActualHeatConjugacy.lean:72,93`. | **Closed** |
| M3 | Quillen metric on the **algebraic** line λ(L)_σ | Actual analytic line DetH = det IH⁰ ⊗ (det IH¹)^∨ (`…CohomologyDeterminant.lean:58`). L² norm at :75. Spectral norm = L² norm · exp(Re ζ₁′(0)/2) (`…DeterminantSpectralNorm.lean:45,70`). Isometry to the harmonic model (`…CohomologyDeterminantMetric`). Missing: the map from λ(L)_σ to DetH (needs M4, M5); the data (A, H) are free, not the Arakelov data (needs M7). | **Reduced** |
| M4 | GAGA: H⁰ surjective; H¹ isomorphism | H⁰: `gagaH0LinearEquivOfFinrank (hrank)` (`GagaFiniteRankBridge.lean:46`), where `hrank` carries the content. H¹: `gagaH1_bijective_of_serre (S : SerreGagaPairingData)` (`GagaSerreDualityBridge.lean:88,110`); `SerreGagaPairingData` is never instantiated. New (`9e14def3`, `123b6877`): the metric conjugate H·conj(a), its transition law, local analyticity, and an analytic representative on each partition chart separately. Missing for H¹, in order: (i) compatibility across charts for completed harmonic vectors; (ii) identification with H⁰(ω⊗L⁻¹) through `omegaAdj` (needs I4); (iii) perfect analytic pairing; (iv) algebraic Serre pairing over ℂ; (v) naturality. | **Reduced, conditional** |
| M5 | Integral S6 lattice ⊗_σ ℂ ≅ λ(L)_σ, then to DetH | `IntegralDetData.ident : lattice ⊗ ℂ ≃ AnalyticDetLine (= ℂ)` (`GagaComparison.lean:213`). Nothing outside `Archimedean/` uses DetH. | Unchanged |
| M6 | Anomaly (Bott–Chern / Polyakov) | Constant scalings only. Area A → cA: spectral defect −6·E.constantTerm·log c and L² defect −6·h⁰·log c (`…DeterminantMetrizedLineAreaScaling.lean:56,81`). Line metric H → dH: pairings multiplied by d, completion unitaries, closed ∂̄ graph transported (`…LineMetricScalingPairing.lean:68,88`, `…GraphTransport.lean:141`). Missing: adjoint, Laplacian and spectral invariance under dH, with the determinant-norm ratio; E.constantTerm = (1−g)/3 + deg L/2 (needs Gauss–Bonnet / Chern–Weil, see note below); spatially varying metrics (`MetricVariation`, `anomaly_relation` are still inputs). | **Reduced** to constant scalings |
| M7 | Arakelov Green function of the actual Laplacian; Arakelov metric on ω; Deligne metric on ⟨L,M⟩ | On `main`: chart transport and a three-chart cocycle for the Green coefficient, from a supplied ρ. `ArakelovGreenSpectralDataExists` (`M5GreenConstruction.lean:221`) is still a hypothesis, and `M5MetrizedDelignePairing.genNorm` is free. On **faltings-branch only** (18 commits): a one-point potential U_q on the actual fibre, from T*T for the actual closed ∂̄. It satisfies ∫U_q·Δ_F t dμ_A = t(q) − V⁻¹∫t dμ_A (`ComplexFibreNormalizedGreenPotential.lean:68`), with log singularity and ∫U_q = 0. Missing: (i) μ_Ar (the measure is an arbitrary smooth density A); (ii) `PreconnectedSpace` is assumed; (iii) a two-point g with symmetry (U_q is chosen separately for each q); smoothness away from q; uniqueness; (iv) instantiating `M5ArakelovGreenData`; (v) Arakelov metrics on O(P) and ω; (vi) Deligne metric (needs I5). | **Reduced** (branch only) |
| M8 | Normalized isometry with its universal constant; Noether 12h = W + Δ + δ_F − 4g·log 2π | Left side actual (`eabdefc5`): `…SpectralMetrizedLine12` and `…L2MetrizedLine12` built from t ∈ DetH, with m5NormDefect(spectral, L², 1) = 6·Re ζ₁′(0), independent of the generator (`…DeterminantMetrizedLine.lean:99,111`). Missing: (i) a `MetrizedDRRInput` built from the actual objects (only modelled instances exist, e.g. `Lemma6.lean:75` with free `logT`); (ii) `rhsArakelov`, `rhsFaltings`, `mu` and the constants (a_g, a₀, c_g) are free fields; (iii) `DeligneUniversalComparison` (`ArithmeticDRRIsometry_Lemma2.lean:68`); (iv) ζ′(−1), the offset a_old(0) = −a_Add(0) + 4·log 2π, and Faltings 1984 p. 411 are unresolved; (v) `IsometryDegreeBridge.deg_defect` (`Lemma5.lean:34`) supplies the degree relation as input. | Left side now actual |
| M9 | Link the degeneration analysis to actual degenerating fibres; δ slopes (4g−1)/(3g) and 4g₁g₂/g | On `main`: graph δ lemmas, Wentworth Lemma 3.3 and the transfer modules. All of these take an arbitrary `Q : H →L[ℝ] H` with `GreenPositive Q` on real ℓ²(ℕ). On **wentworth-branch only** (17 commits): a two-sided circle L² space with \|V\| (`WentworthCircleAbsD.lean:52`); the interior round-disk DtN (`WentworthSmoothDiskDtN.lean:72`); collar, annulus and disk Green identities on the model plane. Missing: (i) the exterior DtN Q of (surface − disk); (ii) `GreenPositive` for an actual Q; (iii) an opNorm for harmonic extension; (iv) a trace-ideal bound for D_ε∘E_t⁻¹; (v) a bridge from the new circle model to the ℓ²(ℕ) model; (vi) a degenerating family, node and s = −log\|t\|; (vii) any link to det′Δ or δ_F. The collar results take the flux hypotheses `hout` and `hbulk` as inputs. | More model results; still not linked |

**Note on E.constantTerm.** It is defined as −Re(areaLog)/(24π) − Re(lineLog)/(8π) (`HeatTwoTermExpansion.lean:58`). The repo proves ζ(0) = constantTerm − #zero modes, and that #zero modes = h⁰. In this heat normalization its value should be (1−g)/3 + deg L/2. This is derived here, not in the repo. It would give the Quillen scaling exponent constantTerm/2 = (1−g)/6 + deg L/4.

---

## 3. Problematic: modelling and evidence

| Id | Problem | Where | Since `e40dd3c` |
|---|---|---|---|
| P3 | `DelignePairing.identification` is proved by its own hypothesis `hsym` | `Mumford/DelignePairingGeom.lean:198` | unchanged; counted as I5 |
| P4 | `mumford_m4_comparison` is near-definitional | `Mumford/MumfordFiniteOrder.lean:138` | unchanged; counted as I8 |
| P5 | Mumford normalization as a bare equation: `hmum : λ(O)^12 = kappa * delta` with κ, δ free. Moved, not closed: `MumfordAbsoluteBridge` (lines 71–136) fixes κ and δ only through `hDeligne` and `hDiscriminant`, which never identify them with ⟨ω,ω⟩ or O(Δ). The docstring "not a disguised assumption" (line 66) is incorrect. | `RelativeRR.lean:131`; `AbsoluteReduction.lean`; `DRR/MumfordAbsoluteBridge.lean` | moved |
| P6 | `ArithCoh.relative_drr` is abstract and never applied to `curveLambda` | `Lattice/DeligneRR.lean:46` | unchanged |
| P9 | **`MumfordDictionary` states its conclusion.** The field `trivial_of_principal` says that a principal lattice difference makes the system trivial on every family. The lattices `I0`, `Pdl`, `Dd` are unconstrained (take them all equal). Affected: `global_mumford_comparison`, `globalMumfordTrivialization`, `global_mumford_canonical`, `MumfordAbsoluteBridge`, and the drr-branch S4 theorems. | `Moduli/MumfordGlue_Dictionary.lean:45` | new (audit, 11 Oct) |
| P10 | **`MUM_glob_conditional` takes the Mumford trivialization `τ_can` as input.** Its `hunits : ∀ u : Rˣ, u = 1 ∨ u = −1` fails whenever 𝓞_K^× ≠ {±1}, so the result is vacuous there. | `Moduli/MumfordRigidity.lean:147` | new (audit, 11 Oct) |
| P11 | **drr-branch keeps the uninhabited `IsometryDegreeBridge`**: ∀ L₁ L₂ μ ≠ 0, deg L₁ = deg L₂ + m5NormDefect L₁ L₂ μ. Taking L₁ = L₂ and μ = 2 gives 0 = −log 2. Main replaced it in `f3deb5ad`. Merging drr-branch with its version winning would bring back a vacuously true `noether_shape_of_isometry`. | `codex/drr-branch:RequestProject/DRR/ArithmeticDRRIsometry_Lemma5.lean:24` | new (audit, 11 Oct) |

**Other supplied hypotheses that carry content.** These are not modelling errors, but each is the open statement in another form:
- `hOrders` (I7);
- `DeligneUniversalComparison` and `deg_defect` (M8);
- `hrank` (M4 H⁰);
- `SerreGagaPairingData` (M4 H¹);
- `hout` and `hbulk` (M9, wentworth-branch).

---

## 4. DRR outputs used by the Parshin records, and what blocks them

| Output | Used in | Blocked by |
|---|---|---|
| Noether: 12h_F = W + Δ + δ_F − 12·log 2π (genus 3) | the W and h formulas; targets (T) and (B) | I6, I7 (f)(g), M3–M8 (incl. `DeligneUniversalComparison`), M9 for the boundary |
| Gate D: K = ⟨ω,ω⟩ ≅ λ₂ ⊗ λ^{-1} on the actual model | Petri section j_ν, Ξ, the Picard direct section | I4, I5 for L = ω, integral H¹(ω²) = 0 |
| Mumford's λ₂ ≃ λ^{13} ⊗ O(−Δ) | Ξ = j_ν ⊗ 1_Δ ∈ λ^9 | I7, I8, P4 |

---

## 5. Order of work

**Short items:**
- relabel or restate P3–P6, P9 and P10;
- delete P11's old structure on drr-branch before any merge;
- I3 (one algebraic lemma);
- M4 H¹ step (i): chart compatibility of the `123b6877` coefficients;
- E.constantTerm identification (Gauss–Bonnet and Chern–Weil on the partition formula).

**Dependency order:**
1. Integral: I4 → I3 → I1 → I5 → I2 (resolves P6) → I6 → I7 (a)→(b)→(c)→(d)/(e)→(f)→(g) (replaces P5, P9, P10; proves `hOrders`) → I8 (replaces P4).
2. Archimedean comparison: M4 H⁰ (`hrank`) → M4 H¹ (i)–(v) → M5 (retarget `IntegralDetData.ident` to DetH).
3. Green and metrics: M7 (μ_Ar density, symmetric two-point g, `M5ArakelovGreenData`, metric on ω; Deligne metric after I5). This also fixes (A, H) in M3.
4. Anomaly: M6 (spectral invariance under dH, constant term, varying metrics).
5. Assembly: M8 (`MetrizedDRRInput` from actual objects; `DeligneUniversalComparison`; constants).
6. Boundary: M9, needed for Noether and I7(g), not for the isometry over smooth fibres.

**The longest chain** is still I7 (a)→(g). Nothing on it moved since `e40dd3c`.

---

## 6. Changes

### At `123b6877` (from `e40dd3c`), with faltings-branch `e20e777d` and wentworth-branch `989c515b`

**Closed:** M2. The actual cA eigenvalue law, heat conjugacy and zeta-determinant ratio are proved; `hscale` is no longer needed.

**Reduced:**
- **M3:** actual analytic DetH with L² and spectral norms.
- **M4:** H¹ partial; per-chart analytic coefficients; `hrank` and `SerreGagaPairingData` remain.
- **M6:** constant area and line-metric scalings.
- **M7:** one-point Green potential on the actual fibre, faltings-branch only.
- **M8:** left side actual.

**More model results, not linked:** M9 (wentworth-branch).

**New problems:** P9, P10, P11, from `docs/Parshin/HOSTILE_AUDIT_2026-10-11.md`. P5 has moved into `MumfordAbsoluteBridge`.

**Fixed on main, still on drr-branch:** the uninhabited degree bridge (`f3deb5ad`).

**Unchanged:** I1–I8, M1, M5, P3, P4, P6.

### At `e40dd3c` (from `58c2c69`)

- **Closed:**
  - P1: Quillen convention (det′Δ)^{−1/2} on det H⁰ ⊗ (det H¹)^∨.
  - P2: `anomaly_ag` removed.
  - P7: audit of the nine flagged modules (355 declarations).
  - P8: documents corrected.
- **Reduced:**
  - M1: zero eigenspace, positive prefix, continuation.
  - M2: to the eigenvalue law.
- **Clarified:** P6 is `relative_drr`, not the ledger fixed in `9ec21e8`.

### At `58c2c69` (from `a3b00ad`)

- P8 resolved.
- M1 reduced.
- P7 reduced.
- I7 got a construction route on `main`.
- P1 became worse because two conventions coexisted; this was fixed at `e40dd3c`.
- **Correction:** the first version missed the Mumford product and symmetric-square modules, which were then on `codex/parshin-ramification` only.
- **Removed:** the one-loop δ sign flag; the model uses −6·log det Y.
