module

public import RequestProject.Jorgenson.ForwardDeligneLineAnomalyCore
public import RequestProject.Jorgenson.ForwardDeligneAnomalyNoether
public import RequestProject.Archimedean.ComplexFibreIntegratedSpectralNormAreaScaling

/-!
# The line-metric family `H_u = e^{uf} H` on `X_σ` and its heat coefficients

For a smooth weight `f` on the actual surface `X_σ` (`ComplexFibreSmoothWeight`) and a smooth
line metric `H` we construct the family `H_u = e^{uf} H` (`ComplexFibreSmoothWeight.lineMetric`;
a genuine coefficient metric: the transition law holds because `f` is a function on the
surface), with the area density `A` fixed, and compute the input of the anomaly formula.

* `lineMetric_laplacian_log`: in charts `Δ_eucl log H_u = u Δ_eucl f + Δ_eucl log H`.
* `weightedHeatLineLogIntegral_lineMetric`: `W_{log H_u}(φ) = W_{log H}(φ) + u ∑∫ φρΔ_eucl f`.
* Curvature forms on `X_σ`: `c₁(L,H) = −(1/4π)Δ_eucl log H` (`c1LineDensity`), its pairing
  `lineCurvaturePairing H φ = ∫ φ c₁(L,H) = −W_{log H}(φ)/(4π)`, the pairing with
  `ddc f = −(1/4π)Δ_eucl f` (`ddcPairing`), and `∫ φ c₁(ω) = omegaCurvaturePairing`
  (`ForwardDeligneAnomalyNoether`, `c₁(ω,h_A) = −(1/2π)K dµ`).
* `lineSeeleyConstant_eq_kappa0`: the weighted Seeley constant of the actual scalar Laplacian
  at `(A, H_u)`, `(1/12π)∫fK dµ − W_{log H_u}(f)/(8π)`, equals
  `kappa0 (∫f c₁(L,H)) (∫f ddc f) (∫ f c₁(ω)) u = ∫ f (½ c₁(L,H_u) − ⅙ c₁(ω))` — the line
  term `−W_{log H}/(8π)` of the Seeley expansion is `½∫f c₁(L,H)`.
* `seeley_lineMetric`: the weighted spectral Seeley expansion at each `H_u` in this form
  (proved, from `exists_spectral_seeley`).
* `zeroModeCount_lineMetric`: the number of zero modes is `dim H⁰`, independent of `u`
  (kernel = holomorphic sections, whose space does not depend on the metric).
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology ContDiff

namespace ArithCoh.Archimedean

set_option synthInstance.maxHeartbeats 400000

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {L : C.X.Modules}

local instance lineAnomalyFamilyPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-! ### The family `H_u = e^{uf} H` -/

/-- The line metric `e^{uf} H` (log squared lengths move by `u f`). -/
def ComplexFibreSmoothWeight.lineMetric (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) (u : ℝ) :
    ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L where
  weight i z := Real.exp (u * W.chart i z) * H.weight i z
  smooth i := (Real.contDiff_exp.comp_contDiffOn
    (contDiffOn_const.mul (W.chart_contDiffOn i))).mul (H.smooth i)
  positive i z hz := mul_pos (Real.exp_pos _) (H.positive i z hz)
  transition i j z hz := by
    have hzi : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target := hz.1
    have hzj : ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z ∈
        (complexFibreLineFrameChart C σ hSmooth L j).target := by
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
      exact (complexFibreLineFrameChart C σ hSmooth L j).map_source hz.2
    have hinv : (complexFibreLineFrameChart C σ hSmooth L j).symm
        (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) =
        (complexFibreLineFrameChart C σ hSmooth L i).symm z := by
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
      exact (complexFibreLineFrameChart C σ hSmooth L j).left_inv hz.2
    rw [W.chart_of_mem i hzi, W.chart_of_mem j hzj, hinv, H.transition i j z hz]
    ring

theorem ComplexFibreSmoothWeight.lineMetric_weight (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) (u : ℝ) (i) (z : ℂ) :
    (W.lineMetric H u).weight i z = Real.exp (u * W.chart i z) * H.weight i z := rfl

theorem ComplexFibreSmoothWeight.lineMetric_zero (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) : W.lineMetric H 0 = H := by
  cases H
  simp only [ComplexFibreSmoothWeight.lineMetric, zero_mul, Real.exp_zero, one_mul]

/-- **Chart curvature law for the line metric**: `Δ_eucl log(e^{uf}H) = uΔ_eucl f + Δ_eucl log H`. -/
theorem ComplexFibreSmoothWeight.lineMetric_laplacian_log
    (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) (u : ℝ)
    (i : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    chartHeatMetricJetLaplacian (fun w => Real.log ((W.lineMetric H u).weight i w)) z =
      u * chartHeatMetricJetLaplacian (W.chart i) z +
        chartHeatMetricJetLaplacian (fun w => Real.log (H.weight i w)) z := by
  have hU := (complexFibreLineFrameChart C σ hSmooth L i).open_target
  have hnh := hU.mem_nhds hz
  rw [← chartHeatMetricJetLaplacian_smul_add u
    (((W.chart_contDiffOn i).contDiffAt hnh).of_le (WithTop.coe_le_coe.mpr le_top))
    ((((H.smooth i).contDiffAt hnh).log (H.positive i z hz).ne').of_le
      (WithTop.coe_le_coe.mpr le_top))]
  apply chartHeatMetricJetLaplacian_congr
  filter_upwards [hnh] with w hw
  change Real.log (Real.exp (u * W.chart i w) * H.weight i w) = _
  rw [Real.log_mul (Real.exp_pos _).ne' (H.positive i w hw).ne', Real.log_exp]

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

local notation "ρ" => complexFibrePartitionComplexWeightTest C σ hSmooth L P

/-- Line law of the weighted line-log coefficient:
`W_{log H_u}(φ) = W_{log H}(φ) + u ∑_i ∫ φ_i ρ_i Δ_eucl f_i`. -/
theorem ComplexFibreSmoothWeight.weightedHeatLineLogIntegral_lineMetric
    (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) (u : ℝ) (φ : P.frames → ℂ → ℝ)
    (hφ : ∀ i : P.frames, ContinuousOn (φ i) (complexFibreLineFrameChart C σ hSmooth L i.val).target) :
    complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P (W.lineMetric H u) φ =
      complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H φ +
        u * W.weightedLaplacianIntegral P φ := by
  unfold complexFibreWeightedHeatLineLogIntegral ComplexFibreSmoothWeight.weightedLaplacianIntegral
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hU := (complexFibreLineFrameChart C σ hSmooth L i.val).open_target
  have hcont : ∀ f : ℂ → ℝ, ContDiffOn ℝ ∞ f (complexFibreLineFrameChart C σ hSmooth L i.val).target →
      Integrable (fun z => ((φ i z : ℂ) * ρ i z) * (chartHeatMetricJetLaplacian f z : ℂ)) := by
    intro f hf
    have := integrable_partitionWeightTest_mul P i (g := fun z =>
      (φ i z : ℂ) * (chartHeatMetricJetLaplacian f z : ℂ))
      ((Complex.continuous_ofReal.comp_continuousOn (hφ i)).mul
        (Complex.continuous_ofReal.comp_continuousOn
          (chartHeatMetricJetLaplacian_continuousOn hU hf)))
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only
    ring
  rw [← integral_const_mul, ← integral_add
    (hcont _ ((H.smooth i.val).log fun z hz => (H.positive i.val z hz).ne'))
    ((hcont _ (W.chart_contDiffOn i.val)).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : ρ i z = 0
  · simp [hz]
  · have hzt : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target :=
      (ρ i).tsupport_subset (subset_tsupport _ hz)
    simp only
    rw [W.lineMetric_laplacian_log H u i.val hzt]
    push_cast
    ring

/-! ### Curvature forms of `L` on `X_σ` -/

/-- The chart density of `c₁(L,H) = −(1/4π) Δ_eucl log H` (`‖e_i‖² = H_i`). -/
def c1LineDensity (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) (i : P.frames)
    (z : ℂ) : ℝ :=
  -(1 / (4 * Real.pi)) * chartHeatMetricJetLaplacian (fun w => Real.log (H.weight i.val w)) z

/-- `∫ φ c₁(L,H)`. -/
def lineCurvaturePairing (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (φ : P.frames → ℂ → ℝ) : ℂ :=
  ∑ i : P.frames, ∫ z : ℂ, ((φ i z : ℂ) * ρ i z) * (c1LineDensity P H i z : ℂ)

/-- `∫ φ ddc f`, `ddc f = −(1/4π) Δ_eucl f`. -/
def ComplexFibreSmoothWeight.ddcPairing (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (φ : P.frames → ℂ → ℝ) : ℂ :=
  ∑ i : P.frames, ∫ z : ℂ, ((φ i z : ℂ) * ρ i z) *
    ((-(1 / (4 * Real.pi)) * chartHeatMetricJetLaplacian (W.chart i.val) z : ℝ) : ℂ)

theorem integral_neg_quarter_pi_mul (g : ℂ → ℂ) :
    ∫ z : ℂ, g z * ((-(1 / (4 * Real.pi)) : ℝ) : ℂ) =
      ((-(1 / (4 * Real.pi)) : ℝ) : ℂ) * ∫ z : ℂ, g z := by
  rw [integral_mul_const, mul_comm]

theorem lineCurvaturePairing_eq (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (φ : P.frames → ℂ → ℝ) :
    lineCurvaturePairing P H φ =
      -(complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H φ) / (4 * (Real.pi : ℂ)) := by
  unfold lineCurvaturePairing complexFibreWeightedHeatLineLogIntegral
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_div, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [c1LineDensity]
  push_cast
  field_simp

theorem ComplexFibreSmoothWeight.ddcPairing_eq (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (φ : P.frames → ℂ → ℝ) :
    W.ddcPairing P φ = -(W.weightedLaplacianIntegral P φ) / (4 * (Real.pi : ℂ)) := by
  unfold ComplexFibreSmoothWeight.ddcPairing ComplexFibreSmoothWeight.weightedLaplacianIntegral
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_div, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  push_cast
  field_simp

/-- `c₁(L,H_u) = c₁(L,H) + u · ddc f` (paired with `φ`). -/
theorem ComplexFibreSmoothWeight.lineCurvaturePairing_lineMetric
    (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) (u : ℝ) (φ : P.frames → ℂ → ℝ)
    (hφ : ∀ i : P.frames, ContinuousOn (φ i) (complexFibreLineFrameChart C σ hSmooth L i.val).target) :
    lineCurvaturePairing P (W.lineMetric H u) φ =
      lineCurvaturePairing P H φ + u * W.ddcPairing P φ := by
  rw [lineCurvaturePairing_eq, lineCurvaturePairing_eq, W.ddcPairing_eq,
    W.weightedHeatLineLogIntegral_lineMetric P H u φ hφ]
  ring

/-- `∫ φ c₁(ω) = −(1/2π) ∫ φ K dµ` (`c1OmegaDensity`). -/
theorem omegaCurvaturePairing_eq (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (φ : P.frames → ℂ → ℝ) :
    omegaCurvaturePairing P A φ =
      -(complexFibreWeightedCurvatureIntegral C σ hSmooth L P A φ) / (2 * (Real.pi : ℂ)) := by
  unfold omegaCurvaturePairing complexFibreWeightedCurvatureIntegral
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_div, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [c1OmegaDensity]
  push_cast
  field_simp

/-! ### The Seeley constant at `H_u` -/

open ArithCoh.Jorgenson.DeligneLineAnomaly

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The weighted Seeley constant of the actual scalar Laplacian at `(A, H_u)`, paired with `f`:
`(1/12π)∫fK dµ − W_{log H_u}(f)/(8π)`. -/
def ComplexFibreSmoothWeight.lineSeeleyConstant (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : ℝ :=
  (complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P)).re / (12 * Real.pi) -
    (complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P (W.lineMetric H u) (W.charts P)).re /
      (8 * Real.pi)

/-- `∫ f c₁(L,H)`, `∫ f ddc f`, `∫ f c₁(ω)` (real parts). -/
def ComplexFibreSmoothWeight.pfL (W : ComplexFibreSmoothWeight C σ hSmooth L) : ℝ :=
  (lineCurvaturePairing P H (W.charts P)).re

def ComplexFibreSmoothWeight.pfd (W : ComplexFibreSmoothWeight C σ hSmooth L) : ℝ :=
  (W.ddcPairing P (W.charts P)).re

def ComplexFibreSmoothWeight.pfω (W : ComplexFibreSmoothWeight C σ hSmooth L) : ℝ :=
  (omegaCurvaturePairing P A (W.charts P)).re

theorem re_div_four_pi (z : ℂ) : (z / (4 * (Real.pi : ℂ))).re = z.re / (4 * Real.pi) := by
  rw [show (4 * (Real.pi : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]

theorem re_div_two_pi (z : ℂ) : (z / (2 * (Real.pi : ℂ))).re = z.re / (2 * Real.pi) := by
  rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]

/-- **The Seeley constant at `H_u` in curvature form**:
`(1/12π)∫fK dµ − W_{log H_u}(f)/(8π) = ½∫f c₁(L,H_u) − ⅙∫f c₁(ω)`. -/
theorem ComplexFibreSmoothWeight.lineSeeleyConstant_eq_kappa0
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) :
    W.lineSeeleyConstant P A H u = kappa0 (W.pfL P H) (W.pfd P) (W.pfω P A) u := by
  have hφ : ∀ i : P.frames, ContinuousOn (W.charts P i)
      (complexFibreLineFrameChart C σ hSmooth L i.val).target :=
    fun i => (W.charts_contDiffOn P i).continuousOn
  unfold ComplexFibreSmoothWeight.lineSeeleyConstant ComplexFibreSmoothWeight.pfL
    ComplexFibreSmoothWeight.pfd ComplexFibreSmoothWeight.pfω kappa0
  rw [W.weightedHeatLineLogIntegral_lineMetric P H u _ hφ, lineCurvaturePairing_eq,
    W.ddcPairing_eq, omegaCurvaturePairing_eq, neg_div, neg_div, neg_div, Complex.neg_re,
    Complex.neg_re, Complex.neg_re, re_div_four_pi, re_div_four_pi, re_div_two_pi, Complex.add_re,
    Complex.re_ofReal_mul]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- The weighted heat trace `∑_i e^{-tλ_i(u)} Re⟨b_i, M_f b_i⟩` of the actual scalar Laplacian
at `(A, H_u)` (`T⁰_u(t)` with zero modes). -/
def ComplexFibreSmoothWeight.lineWeightedHeat (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (t u : ℝ) : ℝ :=
  ∑' i, Real.exp (-t * complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A
      (W.lineMetric H u) i) *
    (⟪complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A (W.lineMetric H u) i,
      W.l2Mul P A (W.lineMetric H u)
        (complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A (W.lineMetric H u) i)⟫_ℂ).re

/-- **Weighted Seeley expansion along the line family** (proved): for each `u`,
`T⁰_u(t) = (∫f dµ_A)/(π t) + κ⁰(u) + O(√t)` with
`κ⁰(u) = ∫ f (½ c₁(L,H_u) − ⅙ c₁(ω))`. -/
theorem ComplexFibreSmoothWeight.seeley_lineMetric (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : ∃ τ > 0, ∃ B ≥ 0, ∀ t > 0, t ≤ τ →
      |W.lineWeightedHeat P A H t u -
        (complexFibreWeightedHeatAreaIntegral C σ hSmooth L P A (W.charts P)).re / Real.pi / t -
        kappa0 (W.pfL P H) (W.pfd P) (W.pfω P A) u| ≤ B * Real.sqrt t := by
  obtain ⟨τ, hτ, -, B, hB, h⟩ := W.exists_spectral_seeley P A (W.lineMetric H u)
  refine ⟨τ, hτ, B, hB, fun t ht htτ => ?_⟩
  obtain ⟨hs, hb⟩ := h t ht htτ
  rw [← W.lineSeeleyConstant_eq_kappa0 P A H u]
  refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans hb)
  rw [Complex.sub_re, Complex.re_tsum hs.of_norm, Complex.sub_re, Complex.add_re,
    Complex.div_ofReal_re, Complex.div_ofReal_re, Complex.div_ofReal_re]
  unfold ComplexFibreSmoothWeight.lineWeightedHeat ComplexFibreSmoothWeight.lineSeeleyConstant
  simp only [Complex.re_ofReal_mul]
  congr 1
  rw [div_div]
  ring

/-! ### Zero modes along the family -/

/-- **The number of zero modes is constant along the line family**: it is `dim H⁰`, and the
Dolbeault `H⁰` (holomorphic sections) does not depend on the metric. -/
theorem ComplexFibreSmoothWeight.zeroModeCount_lineMetric
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) :
    Nat.card (HeatZetaBridge.ZeroIndex
        (complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A
          (W.lineMetric H u))) =
      Nat.card (HeatZetaBridge.ZeroIndex
        (complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H)) := by
  rw [complexFibreIntegratedHeatZeroIndex_card_cohomologyH0,
    complexFibreIntegratedHeatZeroIndex_card_cohomologyH0]
  rfl

end ArithCoh.Archimedean
