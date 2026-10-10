# DRR on `main`: open and problematic items

**Scan point:** `main` at `e40dd3c` (2026-10-10). Earlier versions: `a3b00ad`, then `58c2c69`. The history of each item is in the "Since `a3b00ad`" column and in §6. The changes merged between `58c2c69` and `e40dd3c` were verified by focused audits (8729 jobs, 35 axiom endpoints, standard axioms only); the last full-repository build is at `c7eef98`.

**Scope.** This file lists only:

- items that are not complete;
- items whose statement, modelling or evidence has a problem.

Completed components are left out. For a partly complete component, only the missing part is listed. Signatures were checked on `origin/main`.

**Target** (`docs/DRR_STAGE1_CONSTITUTION.md`). For a regular projective flat arithmetic surface π : X → Spec 𝓞_K and an invertible L:

  λ_π(L)^{12} ≃ O(Δ_π) ⊗ ⟨ω,ω⟩ ⊗ ⟨L, L⊗ω^{-1}⟩^{6},

together with the metrized version: an isometry up to a universal constant, which gives Noether's formula for L = O.

**Count:** 8 integral items (I7 has 7 open steps), 9 metrized items (M1 and M2 reduced), 4 open modelling problems: P3, P4, P5, P6. P1, P2, P7 and P8 are closed (§6).

---

## 1. Open: integral DRR

| Id | Missing statement | What `main` has instead | Since `a3b00ad` |
|---|---|---|---|
| I1 | CUBE (biadditivity of the cross-effect) for **every** L. This needs either insertion of a vertical divisor Γ ⊂ X_p (λ(M(Γ))/λ(M) = O(p)^{χ(Γ, M(Γ)\|_Γ)}) or a `HorizontalPresentation` for every L. | `cube_of_horizontalPresentation (hL : HorizontalPresentation C L)` (`DRR/HorizontalCube/Word.lean`). Nothing constructs `HorizontalPresentation` for general L. | none |
| I2 | VAR1 and VAR2 for every L, as **canonical isomorphisms** | Class level only, for horizontally presented L: `relativeRR_of_horizontalPresentation`, `absoluteRR_of_horizontalPresentation_of_mumford`, `absoluteRR_up/down_of_mumford` | none |
| I3 | Base twist: Det(M ⊗ N) = Det(M)·N^{⊗r}, and invariance of the torsion term | No endpoint. `modDet_tensor_mul` is norm multiplicativity, not this. | none |
| I4 | ω_π and Serre symmetry **independent of the embedding**; Serre normalization beyond ℙ¹; regular ⇒ local complete intersection | `omegaAdj C` = det N ⊗ i*ω_{ℙᴺ}; its docstring disclaims embedding independence. `SERRE_lambda` holds at the chosen embedding. Normalization is checked only for ℙ¹. `RegularImmersionAtlas` is supplied data. | Local hypersurface adjunction added (`RelativeCanonical/LocalAdjunction`, `ArithmeticChartAdjunction`, `HypersurfaceConormal`, `HypersurfaceDeterminant`, `ZeroCodimension`). Independence from the embedding is still not claimed. |
| I5 | The Deligne pairing ⟨L,M⟩ for **arbitrary** L, M, identified with the cross-effect, with bilinearity and symmetry | `crossEffect_eq_normLine` covers finite flat horizontal divisors only. `PairingMaps/*` are abstract maps built from supplied exact rows. `DelignePairing.identification` assumes `hsym` (P3). | none |
| I6 | Gluing the node charts into the surface's cotangent complex; Δ_π = localized c₂(T_π) with its multiplicities | Local algebra only (`NodeCotangentDefect`, `SemistableBookkeeping`) | none |
| **I7** | **MUM-glob:** λ(O)^{12} ≃ ⟨ω,ω⟩ ⊗ O(Δ_π) as a canonical, base-change-compatible trivialization, including the canonical identification on the generic fibre (constitution, decision 4) | **Route:** Mumford's construction through X ×_S X, the diagonal and the symmetric square (107 `Mumford/*` modules, reports `DRR_MUMFORD_FINITE_TENSOR`, `…GEOMETRIC_PRODUCT`, `…RESOLUTION`, `…COHOMOLOGY`, `…COMPARISON`, `…COHERENCE`, `…DESCENT`, `…EXTENSION`, `…ASSEMBLY`, all dated 2026-10-09). The proved steps and the seven open steps (a)–(g) are listed below the table. | **Route integrated into `main`** (previously only on the Parshin branch). The older conditional endpoints listed below remain conditional. |
| I8 | Mumford's λ₂ ≃ λ^{13} ⊗ O(−Δ) for the actual curve (follows from I5 for L = ω together with I7) | `mumford_m4_comparison` is near-definitional (P4) | none |

**I7: proved** (focused checks, 8054–8524 jobs, 79–257 declarations each):

- product Čech complex computes sheaf cohomology in every degree;
- finite three-term surface models for H⁰, H¹, H², with integral determinant lattices;
- determinant transport invariant under homotopy (cone shears);
- integral charts, transitions and cocycles for the symmetric square, without inverting 2;
- the affine diagonal is a closed immersion, with Kähler kernel;
- plane-curve adjunction from formal smoothness (`PlaneSmoothJacobian`, `PlaneUnimodularResidue`, `PlaneSmoothAdjunction`);
- the factor-swap scheme morphism.

**I7: open** (from the reports themselves):

- (a) global gluing and descent of the symmetric-square determinant;
- (b) common restriction models, and independence of the determinant model;
- (c) normalization of graded identity and composition for the determinant;
- (d) equivariance of the factor swap on the signed total complex;
- (e) the diagonal is a Cartier divisor for an arbitrary smooth curve (from local to global);
- (f) the isomorphism λ^{12} ≅ ⟨ω,ω⟩ ⊗ O(Δ) itself;
- (g) integral and boundary extension across singular fibres (needed for Noether's formula).

**Older conditional endpoints for I7** (each takes the conclusion's content as data):

- `absoluteRR_*_of_mumford`, with `hmum` and κ, δ arbitrary;
- `mumford_generic_section_descent`, which needs a supplied generic section μ;
- `MumfordFiniteOrder`, which needs `MumfordPoweredData`;
- `MUM_glob_conditional`, which needs `MumfordData`, `τ_can` and `hunits`;
- `global_mumford_canonical`, which needs `MumfordDictionary`, `MumfordTwoPrimary` and `OddMumfordDatum`;
- `Moduli/DetCohomology`, which needs `DetCohomologyInput`;
- `weierstrassStableFamily`, which takes H2–H6 as variables.

---

## 2. Open: metrized DRR

| Id | Missing statement | What `main` has instead | Since `a3b00ad` |
|---|---|---|---|
| M1 | Identify the degree-one **geometric heat semigroup and its operator trace** | Proved:<ul><li>full degree-one Hilbert basis and eigenvalues (`…FullOneHilbertBasis`, `…FullOneSpectrum`);</li><li>degree-one zero eigenspace (`…OneZeroEigenspace`);</li><li>uniqueness of bounded operators;</li><li>the positive degree-one heat and Dirichlet series equal the degree-zero ones (`…PositiveOneHeatSeries_eq`, `…PositiveOneDirichletSeries_eq`), so det′Δ¹ = det′Δ⁰ at the level of positive spectral series;</li><li>a trace ledger with the weak-Hodge index (`…FullOneTraceLedger`).</li></ul>Merged into `main` at `e40dd3c`: the degree-one zero eigenspace equals the weak harmonic H¹ (`cd20602`); the positive prefix (`7f28946`); spectral continuation (`c4e3bae`). | **Mostly closed**; only the operator-semigroup trace remains |
| M2 | The eigenvalue law λ_{cA} = λ_A / c for the **actual** operator under area scaling. This discharges `hscale` in `constructedZetaDeterminant_ratio_scaling`. | Proved:<ul><li>`complexFibreLineEnergySectionAreaScaleUnitary`: a unitary between the smooth sections for A and c·A;</li><li>`complexFibreLineL2AreaScaleUnitary`: its extension to the completed L² spaces;</li><li>`complexFibreLineL2SmoothDbar_areaScaleUnitary`: ∂̄ commutes with the normalized unitary.</li></ul>The docstrings state that the eigenvalue law is not proved. | **Reduced** to the eigenvalue law |
| M3 | **Quillen metric on the actual line** det H⁰ ⊗ (det H¹)^∨ | `ConstructedSpectralMetricCandidate`: an explicit norm with factor (det′Δ)^{−1/2} on the modeled line `AnalyticDetLine = ℂ`. `constructedSpectralMetricCandidate_eq_inverseTorsionNorm` ties it to the λ convention. It is not identified with the actual determinant line. | Candidate added; convention fixed (P1 closed) |
| M4 | GAGA: surjectivity on H⁰ and the isomorphism on H¹ | Maps and injectivity on H⁰ are proved; the rest is `GagaComparisonData`, never instantiated. `M5GagaRR` is conditional on `CurveRRData`. | none |
| M5 | Identification of the integral S6 lattice with the analytic determinant line | Named input `IntegralDetData`. No archimedean file imports SerreLambda, DRR or Lattice. | none |
| M6 | Anomaly formula (Bott–Chern / Polyakov) | Named inputs `MetricVariation` and `AnalyticDetLineData.anomaly_relation` | none |
| M7 | Arakelov Green function of the actual Laplacian; Arakelov metric on ω; Deligne metric on ⟨L,M⟩ | Named input `ArakelovGreenSpectralDataExists`. In `ScalarGreenOperatorCore`, G is not tied to Δ_Ar. `M5MetrizedDelignePairing.genNorm` is arbitrary. | Newer `M5ScalarLaplacian` integrated; still not tied to Δ_Ar |
| M8 | Normalized isometry with its universal constant, and Noether's formula 12h = W + Δ + δ_F − 4g·log 2π | `arithmeticDRR_isometry` takes `MetrizedDRRInput`. The universal comparison is now the named obligation `DeligneUniversalComparison I : Prop := m5NormDefect I.lamQuillen I.rhsArakelov I.mu = I.NC.a_g` (`DRR/ArithmeticDRRIsometry_Lemma2.lean`); it is not proved. Three further open points: ζ′(−1) is a free real number; the offset a_old(0) = −a_Add(0) + 4·log 2π is unresolved; Faltings 1984, p. 411 is unverified. | a(g) moved into `DeligneUniversalComparison` (P2 closed); the comparison itself is open |
| M9 | Link the degeneration analysis (Faltings graph δ, Wentworth annulus and Fourier) to actual fibres | Graph and real-variable lemmas: general weighted projection bound, intersection-matrix radical, one-loop δ with −6·log det Y. Wentworth Galerkin Neumann identity, annulus ℓ¹ bounds, infinite Fourier graph domain (`58c2c69`). Faltings 1984 Theorem 4(a) with arbitrary fibre multiplicities (`WeightedFibreHodge`: `fibreIntersection_nonpos`, `fibreIntersection_zero_iff_multiple_of_full_fibre`), formal Arakelov divisors (`FormalArakelovDivisor`), finite-graph Poisson existence, Wentworth mixed infinite block. The fibre intersection matrix is still not constructed from geometry; `docs/FALTINGS_1984_SOURCE_AUDIT_PIVOT_2026-10-10.md` maps Faltings 1984 Theorems 1–9 to what `main` has. | More lemmas; still not linked |

---

## 3. Problematic: modelling and evidence

| Id | Problem | Where | Since `a3b00ad` |
|---|---|---|---|
| P3 | **`DelignePairing.identification` is proved by its own hypothesis** `hsym : spanSingleton (L.sec * M.sec) = (pairingLattice4 …).ideal`. | `Mumford/DelignePairingGeom.lean` | unchanged; count it as I5 |
| P4 | **`mumford_m4_comparison` is near-definitional.** Its proof rewrites by `comparison_omega_sq_exact` (under `SerreLatticeData`) and definitions in which ⟨ω,ω⟩ *is* the cross-effect of I2, I0, Iω. | `Mumford/MumfordFiniteOrder.lean:138` | unchanged; count it as I8 |
| P5 | **The Mumford normalization in VAR2 is a bare equation:** `hmum : λ(O)^12 = kappa * delta`, with κ, δ ∈ Pic(𝓞_K) arbitrary, and `cross` not identified with the Deligne pairing. | `DRR/HorizontalCube/RelativeRR.lean:127`; `HorizontalIteration/AbsoluteReduction.lean` | unchanged |
| P6 | **`ArithCoh.relative_drr` is abstract.** It takes the Props `hq : ∀ L M, q (L+M) = q L + q M + b L M` and `hS : ∀ L, q (ω − L) = q L` and is never applied to the actual λ (`curveLambda`); its only consumers are `quad_zsmul_degree` and `MumZero`. Note: commit `9ec21e8` ("Fix P6") addresses a different point, the isometry assembly ledger (`drrIsometryLedger_noGeometricQuillen`, `_noGeometricGaga`, `_noGlobalMumford`); `Lattice/DeligneRR.lean` is unchanged. | `Lattice/DeligneRR.lean` | unchanged. Fix: instantiate with `curveLambda`, or mark it as an abstract template. |

---

## 4. DRR outputs used by the Parshin records, and what blocks them

| Output | Used in | Blocked by |
|---|---|---|
| Noether: 12h_F = W + Δ + δ_F − 12·log 2π (genus 3) | the W and h formulas; targets (T) and (B) | I6, I7 (f)(g), M1–M8 (including `DeligneUniversalComparison`) |
| Gate D: K = ⟨ω,ω⟩ ≅ λ₂ ⊗ λ^{-1} on the actual model | the Petri section j_ν, Ξ, the Picard direct section | I4, I5 for L = ω, integral H¹(ω²) = 0 |
| Mumford's λ₂ ≃ λ^{13} ⊗ O(−Δ) | Ξ = j_ν ⊗ 1_Δ ∈ λ^9 | I7, I8, P4 |

---

## 5. Order of work

**Short items:**

- P3–P6 (restate the hypotheses that the conclusions depend on, or relabel these results as conditional);
- I3 (one algebraic lemma);
- the eigenvalue law in M2.

**Three lines that can run in parallel:**

- integral: I1 → I5 (with I4), then I2 at the level of isomorphisms;
- Mumford: I6 and I7 (a)→(b)→(c)→(d)/(e)→(f)→(g), then I8;
- metrized: M1 remainder → M3 → M4 → M5; M7 → M6; then M2 and M8.

**The longest chain** is I7 (a)→(g). Noether's formula, the DRR output the Parshin records use most, is at its end and also needs M8.

---

## 6. Changes

### At `e40dd3c` (from `58c2c69`)

**Closed:**

- **P1.** `zetaScaledNorm` now uses (det′Δ)^{−1/2} on λ = det H⁰ ⊗ (det H¹)^∨, and the opposite convention is kept as `zetaDualScaledNorm`. `QuillenAnalyticData.quillen_def` is `hQ = hL2 − logDet/2`. Regressions in `Archimedean/DRRQuillenConventionAudit.lean`: `quillen_inverse_torsion_scaling_cancel_h0` and `quillen_dual_orientation_scaling_retains_h0`.
- **P2.** `anomaly_ag` is removed from `MetrizedDRRInput`. a(g) now appears only in the obligation `DeligneUniversalComparison` (see M8).
- **P7.** `DRR/ClaudeGeometricEvidenceAudit.lean` audits the nine flagged Mumford and Moduli modules: 355 declarations, standard axioms only (`5d2ea76`).
- **P8.** `docs/DRR_PROOF_ARCHITECTURE.md` and `docs/DRR_DETERMINANT_API_AUDIT.md` status lines are corrected.

**Reduced:**

- M1: the zero-eigenspace, positive-prefix and continuation merges.
- M2: to the eigenvalue law, now that the area-scaling unitaries are proved.

**Clarified:** P6 refers to `relative_drr` in `Lattice/DeligneRR.lean`, not the assembly ledger fixed in `9ec21e8`.

### At `58c2c69` (from the first version, `a3b00ad`)

**Closed or reduced:**

- P8 (out-of-date documents) is resolved: the README now points to the integration reports and marks the older "C7 assumed" text as historical. `docs/DRR/GAP_MAP_2026-10-10.md` is current.
- M1 is reduced to the identification of the geometric heat trace.
- P7 is reduced to axiom-audit coverage.

**Re-scoped:** I7 now has a construction route on `main`, with seven open steps.

**Changed for the worse:** P1, because two conventions now coexist.

**Correction:** the first version did not mention the Mumford product/symmetric-square modules. On 2026-10-10 at `a3b00ad` they were on `codex/parshin-ramification` only, and the scan covered `main` only.

**Removed:** the earlier flag on the sign of the one-loop δ model; `main` has −6·log det Y.
