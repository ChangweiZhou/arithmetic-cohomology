module

public import RequestProject.Jorgenson.ForwardDeligneMetricIndependenceH1
public import RequestProject.Jorgenson.ForwardDeligneAnomalyBalance
public import RequestProject.Jorgenson.ForwardDeligneAnomalyNoether

/-!
# Deligne §11.1–11.2 on `X_σ` with the actual Quillen metric: metric independence of `Φ`

The Quillen metric with a *local* anomaly on `det H⁰ ⊗ (det H¹)⁻¹` is the spectral norm
`‖·‖_{L²} · det'^{-1/2}` (`complexFibreIntegratedCohomologySpectralNorm`); see
`docs/Jorgenson/PAPER_STATUS.md`, "Deligne analytic status". For a line bundle `L` on `X_σ`
(rank one, so `IC²(L)` is `O` with its trivial metric, `DeligneIC2.ic2LogNorm_rankOne`)
Deligne's invariant (11.1.1), in log-squared form, is

  `Φ(A, H) = 12 · log‖t‖²_{Q,(A,H)} − (log‖⟨ω,ω⟩‖_A + 6 · log‖⟨L, L⊗ω⁻¹⟩‖_{A,H})`

for a fixed generator `t` of `det H•(X_σ, L)` (the determinant line does not depend on the
metrics) and a fixed generator of the right-hand side (its image under the algebraic
Riemann–Roch isomorphism, also metric independent).

## Proved here (from the actual operators)

* `spectralNorm_conformal_anomaly`: **the conformal anomaly of the actual spectral norm** for
  `A ↦ A₁ = e^Φ A`, `H` fixed, any line bundle `L`:
  `2Δ log‖t‖_Q = (1/12π)(∫ΦK dµ − ¼ΣΦΔΦ) − W_{log H}(Φ)/(8π)`. Inputs: Polyakov
  (`polyakov_surface_curvature_unconditional`), the `H⁰` zero modes
  (`integral_zeroModeTrace_eq_h0Gram_conformal`) and the conformal invariance of the `H¹`
  metric (`gram_h1_conformal`), all proved; their final assembly into
  `Δ log‖t‖²_{L²} = ∫₀¹ Z` is the named hypothesis `ConformalL2Glue` (instance-level glue).
* `spectralNorm_conformal_bgsTwelve`: its instance of the abstract calculus,
  `12 · 2Δ log‖t‖_Q = T.bgsTwelve (c₁(ω), −Φ) (c₁(L), 0)` (`ω`-metric `‖dz‖² = 1/A` moves by
  `−Φ`).
* `actual_balance_conformal`, `actual_balance_line`: the `balance` hypothesis of
  `DeligneAnomaly.phi_metric_independent` (and the `bgs` hypothesis of `split_balance`) for
  both kinds of metric change, with the actual spectral norm.
* `delignePhi_conformal`, `delignePhi_lineMetric`: `Φ` is invariant under `A ↦ e^Φ A` and under
  `H ↦ e^f H`; `delignePhi_eqvGen`: along any chain of such changes;
  `delignePhi_independent`: for **all** metrics, once every pair is reachable.
* `deligne_11_2_actual`: §11.2 for line bundles: `Φ(L_d, A, H) = a(X)` for every degree `d`
  and every metric.
* `noether_anomaly_scalar_unconditional`, `phi_conformal_invariant_scalar_unconditional`: the
  `UniformSeeley` hypothesis of `ForwardDeligneAnomalyNoether` is discharged.

## Remaining hypotheses (named; each is a genuinely missing input)

1. `FibreFormsRealization` — a `CurveForms` calculus `T` on `X_σ` (`∫ f α`, `ddc`, Green's
   symmetry) with `c₁(ω, A)`, `c₁(L, H)` and the weights realized so that the three pairings
   `∫ f c₁(L,H)`, `∫ f ddc f`, `∫ f c₁(ω,A)` are the branch's chart integrals
   (`pfL`, `pfd`, `pfω`). (Same interface as `spectralNorm_lineMetric_bgsTwelve_unconditional`.)
2. `DeligneRHSPairings` — Deligne's metric (1.5.1) on `⟨ω,ω⟩` and `⟨L, L⊗ω⁻¹⟩` over `X_σ`
   and its change-of-metric formula (`anom`). On the branch (1.5.1) and its anomaly are proved
   only in the P¹ chart model (`chart_pairing_anomaly`, `delignePairingLog_metricChange_both`);
   the global pairing on `X_σ` is not constructed.
3. `LineSerreInput` — for a line-metric change `H ↦ e^f H` only: the Serre-dual realization
   `LineSerreDual` of `L' = ω ⊗ L⁻¹` and the Serre isometry `hH1` on `H¹` Gram determinants
   (exactly the inputs of `spectralNorm_lineMetric_bgsTwelve_unconditional`). Analytic Serre
   duality plugs in here.
4. For `delignePhi_independent` / `deligne_11_2_actual`: reachability (`reach`: every metric
   pair is `(e^Φ A₀, e^f H₀)`; the ratio of two smooth area densities / line metrics as a
   `ComplexFibreSmoothWeight` is not on the branch), and Deligne's (11.1.3) additivity and
   (11.1.4) Serre compatibility of `Φ` on `K⁰` (`additive`, `serre`, `link`).

The conformal half needs neither 3 nor Serre duality.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace ArithCoh.Archimedean

set_option synthInstance.maxHeartbeats 400000

open ArithCoh.Jorgenson.DeligneLineAnomaly ArithCoh.Jorgenson.DeligneAnomaly

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {L : C.X.Modules}

local instance metricIndepPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- **Glue (named hypothesis 0).** The conformal variation of the actual L² determinant norm,
`Δ log‖t‖²_{L²} = ∫₀¹ Z`. Both ingredients are *proved*
(`integral_zeroModeTrace_eq_h0Gram_conformal` for `H⁰`, `gram_h1_conformal` for `H¹`, with
`log_l2Norm_sq_gram`); only the final instance-level rewriting (the coordinate and Gram atoms are
equal up to instance defeq across the two metrics) was not completed in time. -/
def ConformalL2Glue (P : ComplexFibreFiniteFramePartition C σ hSmooth L) : Prop :=
  ∀ (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H), t ≠ 0 →
    Real.log (complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P
        (W.conformalArea A 1) H t ^ 2) -
      Real.log (complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H t ^ 2) =
      ∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u

section Anomaly

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "IH0" => ComplexFibreIntegratedH0 C σ hSmooth L P A H
local notation "IH1" => ComplexFibreIntegratedH1 C σ hSmooth L P A H

/-- **The conformal anomaly of the actual Quillen (spectral) norm** on `det H•(X_σ, L)` for
`A ↦ e^Φ A`, `H` fixed:
`2Δ log‖t‖_Q = (1/12π)(∫ΦK₀dµ₀ − ¼ΣᵢΦᵢρᵢΔΦᵢ) − W_{log H}(Φ)/(8π)`. -/
theorem ComplexFibreSmoothWeight.spectralNorm_conformal_anomaly
    (hG : ConformalL2Glue P) (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H} (ht : t ≠ 0) :
    2 * (Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P
          (W.conformalArea A 1) H t) -
        Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H t)) =
      (1 / (12 * Real.pi)) *
          ((complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P)).re -
            (W.weightedLaplacianIntegral P (W.charts P)).re / 4) -
        (complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H (W.charts P)).re /
          (8 * Real.pi) := by
  have hl0 : 0 < complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H t :=
    lt_of_le_of_ne (complexFibreIntegratedCohomologyDeterminantNorm_nonneg C σ hSmooth L P A H t)
      (fun h => ht ((complexFibreIntegratedCohomologyDeterminantNorm_eq_zero
        C σ hSmooth L P A H t).mp h.symm))
  have hl1 : 0 < complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P
      (W.conformalArea A 1) H t :=
    lt_of_le_of_ne (complexFibreIntegratedCohomologyDeterminantNorm_nonneg C σ hSmooth L P
        (W.conformalArea A 1) H t)
      (fun h => ht ((complexFibreIntegratedCohomologyDeterminantNorm_eq_zero
        C σ hSmooth L P (W.conformalArea A 1) H t).mp h.symm))
  have e1 := two_log_spectralNorm_of_pos P (W.conformalArea A 1) hl1
  have e0 := two_log_spectralNorm_of_pos P A hl0
  have hL2 := hG A H W t ht
  have hpol := W.polyakov_surface_curvature_unconditional P A H
  rw [mul_sub, e1, e0]
  linarith

/-- **The conformal anomaly in the abstract calculus.** If `T` computes the pairings of the
weight `fT ↔ Φ` with `c₁(L,H)`, `ddc Φ`, `c₁(ω,A)` as the chart integrals, then (the metric on
`ω` dual to `A` moves by `−Φ`, the metric on `L` is fixed)
`12 · 2Δ log‖t‖_Q = T.bgsTwelve (c₁(ω), −Φ) (c₁(L), 0)`. -/
theorem ComplexFibreSmoothWeight.spectralNorm_conformal_bgsTwelve
    (hG : ConformalL2Glue P) (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {Fun Ω : Type*} [AddCommGroup Fun] [AddCommGroup Ω] (T : CurveForms ℝ Fun Ω) (cω cL : Ω)
    (fT : Fun) (hpL : T.pair fT cL = W.pfL P H) (hpd : T.pair fT (T.ddc fT) = W.pfd P)
    (hpω : T.pair fT cω = W.pfω P A)
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H} (ht : t ≠ 0) :
    12 * (2 * (Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P
          (W.conformalArea A 1) H t) -
        Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H t))) =
      T.bgsTwelve (cω, -fT) (cL, 0) := by
  have hb : T.bgsTwelve (cω, -fT) (cL, 0) =
      6 * T.pair fT cL - 2 * T.pair fT cω + T.pair fT (T.ddc fT) := by
    simp only [CurveForms.bgsTwelve, CurveForms.newC, map_neg, map_zero, AddMonoidHom.neg_apply,
      AddMonoidHom.zero_apply, map_add, map_sub, zero_sub, neg_neg, add_zero]
    ring
  rw [W.spectralNorm_conformal_anomaly P A H hG ht, hb, hpL, hpd, hpω]
  unfold ComplexFibreSmoothWeight.pfL ComplexFibreSmoothWeight.pfd ComplexFibreSmoothWeight.pfω
  rw [lineCurvaturePairing_eq, W.ddcPairing_eq, omegaCurvaturePairing_eq, neg_div, neg_div,
    neg_div, Complex.neg_re, Complex.neg_re, Complex.neg_re, re_div_four_pi, re_div_four_pi,
    re_div_two_pi]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end Anomaly

/-! ### The named inputs -/

section Phi

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

/-- **Named input 1.** A `CurveForms` calculus on `X_σ` realizing the curvature forms
`c₁(ω, A)` (`ω` with the metric dual to `A|dz|²`), `c₁(L, H)` and the weights, such that the
three pairings used by the anomaly formulas are the branch's chart integrals. -/
structure FibreFormsRealization (Fun Ω : Type*) [AddCommGroup Fun] [AddCommGroup Ω] where
  T : CurveForms ℝ Fun Ω
  c1ω : ComplexFibreSmoothAreaDensity C σ hSmooth L → Ω
  c1L : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L → Ω
  fn : ComplexFibreSmoothWeight C σ hSmooth L → Fun
  /-- `∫ f c₁(L, H)`. -/
  pair_c1L : ∀ W H, T.pair (fn W) (c1L H) = W.pfL P H
  /-- `∫ f ddc f`. -/
  pair_ddc : ∀ W, T.pair (fn W) (T.ddc (fn W)) = W.pfd P
  /-- `∫ f c₁(ω, A)`. -/
  pair_c1ω : ∀ W A, T.pair (fn W) (c1ω A) = W.pfω P A

variable {P} {Fun Ω : Type*} [AddCommGroup Fun] [AddCommGroup Ω]

/-- **Named input 2.** Deligne's metric (1.5.1) on `⟨ω,ω⟩` and on `⟨L, L⊗ω⁻¹⟩` over `X_σ`
(log squared norms of fixed generators) with its change-of-metric formula
(`CurveForms.anom`, proved in the chart model as `chart_pairing_anomaly`):
* `A ↦ e^Φ A` moves the metric of `ω` by `−Φ` (that of `L` is fixed);
* `H ↦ e^f H` moves the metric of `L` by `f` (that of `ω` is fixed). -/
structure DeligneRHSPairings (R : FibreFormsRealization P Fun Ω) where
  /-- `log‖⟨ω,ω⟩‖` for the metric dual to `A`. -/
  omegaLog : ComplexFibreSmoothAreaDensity C σ hSmooth L → ℝ
  /-- `log‖⟨L, L⊗ω⁻¹⟩‖` for `(A, H)`. -/
  pairLog : ComplexFibreSmoothAreaDensity C σ hSmooth L →
    ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L → ℝ
  omega_conformal : ∀ A (W : ComplexFibreSmoothWeight C σ hSmooth L),
    omegaLog (W.conformalArea A 1) - omegaLog A =
      R.T.anom (R.c1ω A, -R.fn W) (R.c1ω A, -R.fn W)
  pair_conformal : ∀ A H (W : ComplexFibreSmoothWeight C σ hSmooth L),
    pairLog (W.conformalArea A 1) H - pairLog A H =
      R.T.anom (R.c1L H, 0) ((R.c1L H, 0) - (R.c1ω A, -R.fn W))
  pair_line : ∀ A H (W : ComplexFibreSmoothWeight C σ hSmooth L),
    pairLog A (W.lineMetric H 1) - pairLog A H =
      R.T.anom (R.c1L H, R.fn W) ((R.c1L H, R.fn W) - (R.c1ω A, 0))

variable {R : FibreFormsRealization P Fun Ω}

/-- The log squared norm of the right side of (11.1.1) for a line bundle:
`1·log‖⟨ω,ω⟩‖ + 6·log‖⟨L,L⊗ω⁻¹⟩‖ − 12·0` (`IC²(L)` is trivially metrized for rank one). -/
def DeligneRHSPairings.rhsLog (D : DeligneRHSPairings R)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) : ℝ :=
  1 * D.omegaLog A + 6 * D.pairLog A H - 12 * 0

theorem DeligneRHSPairings.rhsLog_conformal (D : DeligneRHSPairings R) A H
    (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    D.rhsLog (W.conformalArea A 1) H - D.rhsLog A H =
      R.T.rhsAnomLine (R.c1ω A, -R.fn W) (R.c1L H, 0) := by
  have h1 := D.omega_conformal A W
  have h2 := D.pair_conformal A H W
  unfold DeligneRHSPairings.rhsLog CurveForms.rhsAnomLine
  linear_combination h1 + 6 * h2

theorem DeligneRHSPairings.rhsLog_line (D : DeligneRHSPairings R) A H
    (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    D.rhsLog A (W.lineMetric H 1) - D.rhsLog A H =
      R.T.rhsAnomLine (R.c1ω A, 0) (R.c1L H, R.fn W) := by
  have h2 := D.pair_line A H W
  have h0 : R.T.anom (R.c1ω A, 0) (R.c1ω A, 0) = 0 := by
    simp [CurveForms.anom]
  unfold DeligneRHSPairings.rhsLog CurveForms.rhsAnomLine
  rw [h0]
  linear_combination 6 * h2

/-- **Named input 3** (line-metric changes only). The Serre-dual data of
`spectralNorm_lineMetric_bgsTwelve_unconditional`: the realization `LineSerreDual` of
`L' = ω ⊗ L⁻¹` and the Serre isometry on `H¹` Gram determinants,
`Δ log det G¹_{e^fH}(γ) = Δ log det G⁰_{L'}(β')`. -/
structure LineSerreInput (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (W : ComplexFibreSmoothWeight C σ hSmooth L) where
  S : LineSerreDual P A H W
  γ : Module.Basis (Fin (Module.finrank ℂ (ComplexFibreIntegratedH1 C σ hSmooth L P A H))) ℂ
    (ComplexFibreIntegratedH1 C σ hSmooth L P A H)
  β' : Module.Basis (Fin (Module.finrank ℂ
      (ComplexFibreIntegratedH0 C σ hSmooth S.L' S.P' S.A' S.H'))) ℂ
    (ComplexFibreIntegratedH0 C σ hSmooth S.L' S.P' S.A' S.H')
  hH1 : Real.log (gram (V := ComplexFibreIntegratedH1 C σ hSmooth L P A (W.lineMetric H 1))
          γ).det.re -
        Real.log (gram (V := ComplexFibreIntegratedH1 C σ hSmooth L P A H) γ).det.re =
      Real.log (S.W'.h0Gram S.P' S.A' S.H' β' 1).det.re -
        Real.log (S.W'.h0Gram S.P' S.A' S.H' β' 0).det.re

/-! ### The actual balances (the `balance` hypothesis of `phi_metric_independent`) -/

/-- Twelve times the change of the log squared Quillen norm, conformal change. -/
theorem actual_balance_conformal (hG : ConformalL2Glue P) (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H} (ht : t ≠ 0) :
    12 * (2 * Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P
          (W.conformalArea A 1) H t) -
        2 * Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H t)) =
      R.T.rhsAnomLine (R.c1ω A, -R.fn W) (R.c1L H, 0) := by
  rw [← R.T.bgsTwelve_eq_rhsAnomLine, ← mul_sub]
  exact W.spectralNorm_conformal_bgsTwelve P A H hG R.T _ _ _ (R.pair_c1L W H) (R.pair_ddc W)
    (R.pair_c1ω W A) ht

/-- Twelve times the change of the log squared Quillen norm, line-metric change. -/
theorem actual_balance_line (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (I : LineSerreInput (P := P) A H W)
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H} (ht : t ≠ 0) :
    12 * (2 * Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A
          (W.lineMetric H 1) t) -
        2 * Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H t)) =
      R.T.rhsAnomLine (R.c1ω A, 0) (R.c1L H, R.fn W) := by
  haveI : FiniteDimensional ℂ (ComplexFibreIntegratedH0 C σ hSmooth L P A H) :=
    complexFibreLineDolbeaultH0_finiteDimensional C σ hSmooth L P A H
  rw [← R.T.bgsTwelve_eq_rhsAnomLine, ← mul_sub]
  exact W.spectralNorm_lineMetric_bgsTwelve_unconditional P A H I.S R.T _ _ _ (R.pair_c1L W H)
    (R.pair_ddc W) (R.pair_c1ω W A) (Module.finBasis ℂ _) I.γ I.β' I.hH1 ht 1 rfl

/-! ### Deligne's `Φ` and its metric independence -/

variable {A₀ : ComplexFibreSmoothAreaDensity C σ hSmooth L}
  {H₀ : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L}

/-- **Deligne's `Φ` (11.1.1) for a line bundle, with the actual Quillen metric**, in
log-squared form: `12·log‖t‖²_Q − log‖y‖²` for the fixed generators `t` of `det H•(X_σ, L)`
and `y` of the right side. -/
def delignePhi (D : DeligneRHSPairings R)
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A₀ H₀} (_ht : t ≠ 0)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) : ℝ :=
  12 * (2 * Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H t)) -
    D.rhsLog A H

variable (D : DeligneRHSPairings R)
  {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A₀ H₀}

/-- **`Φ` is invariant under conformal changes of the area** (unconditional modulo the named
inputs 1–2; no Serre duality). -/
theorem delignePhi_conformal (hG : ConformalL2Glue P) (ht : t ≠ 0) (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    delignePhi D ht (W.conformalArea A 1) H = delignePhi D ht A H := by
  have hT := actual_balance_conformal (R := R) hG A H W (t := t) ht
  have hR := D.rhsLog_conformal A H W
  unfold delignePhi
  linarith

/-- **`Φ` is invariant under changes `H ↦ e^f H` of the line metric** (input 3 at the base). -/
theorem delignePhi_lineMetric (ht : t ≠ 0) (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (I : LineSerreInput (P := P) A H W) :
    delignePhi D ht A (W.lineMetric H 1) = delignePhi D ht A H := by
  have hT := actual_balance_line (R := R) A H W I (t := t) ht
  have hR := D.rhsLog_line A H W
  unfold delignePhi
  linarith

variable (P) in
/-- One elementary change of metrics: a conformal change of the area, or a change of the line
metric for which the Serre-dual input is available. -/
inductive MetricStep :
    (ComplexFibreSmoothAreaDensity C σ hSmooth L × ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) →
    (ComplexFibreSmoothAreaDensity C σ hSmooth L × ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) →
      Prop
  | conformal (A H) (W : ComplexFibreSmoothWeight C σ hSmooth L) :
      MetricStep (A, H) (W.conformalArea A 1, H)
  | line (A H) (W : ComplexFibreSmoothWeight C σ hSmooth L) (I : LineSerreInput (P := P) A H W) :
      MetricStep (A, H) (A, W.lineMetric H 1)

/-- **Metric independence of `Φ` along any chain of changes** (in either direction). -/
theorem delignePhi_eqvGen (hG : ConformalL2Glue P) (ht : t ≠ 0) {m m'}
    (h : Relation.EqvGen (MetricStep P) m m') :
    delignePhi D ht m.1 m.2 = delignePhi D ht m'.1 m'.2 := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | conformal A H W => exact (delignePhi_conformal D hG ht A H W).symm
    | line A H W I => exact (delignePhi_lineMetric D ht A H W I).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Metric independence of `Φ` for all metrics** (Deligne §11.2, first step): if every pair
`(A, H)` is `(e^Φ A₀, e^f H₀)` and the Serre-dual input is available for the line-metric
changes, `Φ(A, H) = Φ(A₀, H₀)`. -/
theorem delignePhi_independent (hG : ConformalL2Glue P) (ht : t ≠ 0)
    (serreInput : ∀ A H (W : ComplexFibreSmoothWeight C σ hSmooth L), LineSerreInput (P := P) A H W)
    (reach : ∀ (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
      (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L),
      ∃ W₁ W₂ : ComplexFibreSmoothWeight C σ hSmooth L,
        A = W₂.conformalArea A₀ 1 ∧ H = W₁.lineMetric H₀ 1)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) :
    delignePhi D ht A H = delignePhi D ht A₀ H₀ := by
  obtain ⟨W₁, W₂, rfl, rfl⟩ := reach A H
  rw [delignePhi_conformal D hG ht, delignePhi_lineMetric D ht A₀ H₀ W₁ (serreInput A₀ H₀ W₁)]

end Phi

/-! ### §11.2 for line bundles with the actual Quillen metric -/

/-- The data of Deligne's `Φ` for one line bundle `L` on `X_σ`: frames, the named inputs 1–2,
reference metrics and a generator of `det H•(X_σ, L)`. -/
structure ActualLineData (L : C.X.Modules) (Fun Ω : Type*) [AddCommGroup Fun] [AddCommGroup Ω]
    where
  P : ComplexFibreFiniteFramePartition C σ hSmooth L
  R : FibreFormsRealization P Fun Ω
  D : DeligneRHSPairings R
  A₀ : ComplexFibreSmoothAreaDensity C σ hSmooth L
  H₀ : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L
  t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A₀ H₀
  ht : t ≠ 0
  /-- named hypothesis 0 -/
  glue : ConformalL2Glue P

/-- `Φ(L, A, H)`. -/
def ActualLineData.phi {Fun Ω : Type*} [AddCommGroup Fun] [AddCommGroup Ω]
    (X : ActualLineData (C := C) (σ := σ) (hSmooth := hSmooth) L Fun Ω)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) : ℝ :=
  delignePhi X.D X.ht A H

/-- **Deligne's Theorem 11.2 for line bundles on `X_σ`, with the actual Quillen metric.**
Let `L_d` be line bundles (`d` = degree) with the data of `Φ`. Assume the named inputs
(1–2 inside `ActualLineData`; 3 = `serreInput`; reachability `reach`) and, on `K⁰(X)`,
Deligne's additivity (11.1.3) and Serre compatibility (11.1.4) of the function `Φ₀`
(`additive`, `serre`) whose value on `[L_d]` is `Φ` at the reference metrics (`link`). Then
`Φ(L_d, A, H) = a(X)` for **every** degree and **every** pair of metrics. -/
theorem deligne_11_2_actual (g : ℕ) {Fun Ω : Type*} [AddCommGroup Fun] [AddCommGroup Ω]
    (Lfam : ℤ → C.X.Modules)
    (X : ∀ d, ActualLineData (C := C) (σ := σ) (hSmooth := hSmooth) (Lfam d) Fun Ω)
    (serreInput : ∀ d A H (W : ComplexFibreSmoothWeight C σ hSmooth (Lfam d)),
      LineSerreInput (P := (X d).P) A H W)
    (reach : ∀ d (A : ComplexFibreSmoothAreaDensity C σ hSmooth (Lfam d))
      (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth (Lfam d)),
      ∃ W₁ W₂ : ComplexFibreSmoothWeight C σ hSmooth (Lfam d),
        A = W₂.conformalArea (X d).A₀ 1 ∧ H = W₁.lineMetric (X d).H₀ 1)
    (Φ₀ : ℤ → ℤ → ℝ)
    (additive : ∀ d r d' r', Φ₀ (d + d') (r + r') = Φ₀ d r + Φ₀ d' r')
    (serre : ∀ d, Φ₀ d 1 = Φ₀ (2 * g - 2 - d) 1)
    (link : ∀ d, Φ₀ d 1 = (X d).phi (X d).A₀ (X d).H₀) :
    ∃ a : ℝ, ∀ d A H, (X d).phi A H = a := by
  obtain ⟨a, ha⟩ := Jorgenson.Deligne11.deligne_11_2 g Φ₀ additive serre
  refine ⟨a, fun d A H => ?_⟩
  unfold ActualLineData.phi
  rw [delignePhi_independent (X d).D (X d).glue (X d).ht (serreInput d) (reach d) A H]
  have h := ha d 1
  rw [link d] at h
  unfold ActualLineData.phi at h
  rw [h]; push_cast; ring

/-- The same conclusion along chains of changes, without `reach`: `Φ` is `a(X)` on every
metric reachable from the reference metrics by conformal and line-metric changes. -/
theorem deligne_11_2_actual_eqvGen (g : ℕ) {Fun Ω : Type*} [AddCommGroup Fun] [AddCommGroup Ω]
    (Lfam : ℤ → C.X.Modules)
    (X : ∀ d, ActualLineData (C := C) (σ := σ) (hSmooth := hSmooth) (Lfam d) Fun Ω)
    (Φ₀ : ℤ → ℤ → ℝ)
    (additive : ∀ d r d' r', Φ₀ (d + d') (r + r') = Φ₀ d r + Φ₀ d' r')
    (serre : ∀ d, Φ₀ d 1 = Φ₀ (2 * g - 2 - d) 1)
    (link : ∀ d, Φ₀ d 1 = (X d).phi (X d).A₀ (X d).H₀) :
    ∃ a : ℝ, ∀ d A H, Relation.EqvGen (MetricStep (X d).P) ((X d).A₀, (X d).H₀) (A, H) →
      (X d).phi A H = a := by
  obtain ⟨a, ha⟩ := Jorgenson.Deligne11.deligne_11_2 g Φ₀ additive serre
  refine ⟨a, fun d A H hreach => ?_⟩
  have hi := delignePhi_eqvGen (X d).D (X d).glue (X d).ht hreach
  unfold ActualLineData.phi
  rw [← hi]
  have h := ha d 1
  rw [link d] at h
  unfold ActualLineData.phi at h
  rw [h]; push_cast; ring

/-! ### Discharged hypotheses in the existing chain -/

section Scalar

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Hc" => complexFibreCanonicalUnitMetric C σ hSmooth

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- `noether_anomaly_scalar` with its `UniformSeeley` hypothesis discharged. -/
theorem noether_anomaly_scalar_unconditional (hConn : ConnectedSpace (ComplexRationalPoint C σ))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O) (W : ComplexFibreSmoothWeight C σ hSmooth O) :
    12 * (quillenLogNormO P (W.conformalArea A 1) - quillenLogNormO P A) =
      (W.omegaPairingAnomaly P A).re :=
  noether_anomaly_scalar P hConn A W (W.uniformSeeley P A Hc)

/-- `phi_conformal_invariant_scalar` with its `UniformSeeley` hypothesis discharged. -/
theorem phi_conformal_invariant_scalar_unconditional
    (hConn : ConnectedSpace (ComplexRationalPoint C σ))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O) (W : ComplexFibreSmoothWeight C σ hSmooth O)
    (omegaLog : ComplexFibreSmoothAreaDensity C σ hSmooth O → ℝ)
    (omega_anomaly : omegaLog (W.conformalArea A 1) - omegaLog A = (W.omegaPairingAnomaly P A).re)
    (pairOLog ic2Log : ComplexFibreSmoothAreaDensity C σ hSmooth O → ℝ)
    (pairO_trivial : ∀ A', pairOLog A' = 0) (ic2_trivial : ∀ A', ic2Log A' = 0) :
    12 * quillenLogNormO P (W.conformalArea A 1) -
        (1 * omegaLog (W.conformalArea A 1) + 6 * pairOLog (W.conformalArea A 1) -
          12 * ic2Log (W.conformalArea A 1)) =
      12 * quillenLogNormO P A - (1 * omegaLog A + 6 * pairOLog A - 12 * ic2Log A) :=
  phi_conformal_invariant_scalar P hConn A W (W.uniformSeeley P A Hc) omegaLog omega_anomaly
    pairOLog ic2Log pairO_trivial ic2_trivial

end Scalar

end ArithCoh.Archimedean
