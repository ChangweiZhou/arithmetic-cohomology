module

public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Polyakov

/-!
# Line-metric rescaling and spin metrics on a `LineAtlas`

Port to an arbitrary `LineAtlas` of the chart-level part of
`ForwardDeligneLineAnomalyFamily` (the X_σ line family `H_u = e^{uf}H`), plus the facts about
spin metrics `H = A^{-1/2}` used by the spin Polyakov formula:

* `lineScale W H u`: the line metric `e^{uf} H` (a genuine coefficient metric);
  `lineScale_laplacian_log`, `weightedHeatLineLogIntegral_lineScale`:
  `W_{log H_u}(φ) = W_{log H}(φ) + u ∑∫ φρΔ_eucl f`;
* `scaleWeight W c`: the weight `c·f`; its chart pullback is `c·f_i` (`scaleWeight_chart`), and
  `weightedLaplacianIntegral_scaleWeight`, `weightedCurvatureIntegral_scale`: bilinearity of the
  chart integrals;
* `conformalArea_scaleWeight_twice`: `e^{f/2}(e^{f/2}A) = e^f A` (as structures);
* `weightedHeatLineLogIntegral_of_spin`: if `H = 1/√A` then `W_{log H}(φ) = ∫ φ K dµ_A`
  (`log H = −½ log A`, `W_{log A} = −2 ∫ φ K dµ`).
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.SpinPolyakov

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

/-! ### Extensionality of the analytic data -/

theorem areaDensity_ext {A B : ComplexFibreSmoothAreaDensity 𝔛} (h : A.weight = B.weight) :
    A = B := by
  cases A; cases B; cases h; rfl

theorem lineMetric_ext {H K : ComplexFibreSmoothLineCoefficientMetric 𝔛}
    (h : H.weight = K.weight) : H = K := by
  cases H; cases K; cases h; rfl

/-! ### The line family `e^{uf} H` -/

/-- The line metric `e^{uf} H`. -/
def lineScale (W : ComplexFibreSmoothWeight 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (u : ℝ) : ComplexFibreSmoothLineCoefficientMetric 𝔛 where
  weight i z := Real.exp (u * W.chart i z) * H.weight i z
  smooth i := (Real.contDiff_exp.comp_contDiffOn
    (contDiffOn_const.mul (W.chart_contDiffOn i))).mul (H.smooth i)
  positive i z hz := mul_pos (Real.exp_pos _) (H.positive i z hz)
  transition i j z hz := by
    have hzi : z ∈ (complexFibreLineFrameChart 𝔛 i).target := hz.1
    have hzj : ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z ∈ (complexFibreLineFrameChart 𝔛 j).target := by
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
      exact (complexFibreLineFrameChart 𝔛 j).map_source hz.2
    have hinv : (complexFibreLineFrameChart 𝔛 j).symm
        (((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)) z) =
        (complexFibreLineFrameChart 𝔛 i).symm z := by
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
      exact (complexFibreLineFrameChart 𝔛 j).left_inv hz.2
    rw [W.chart_of_mem i hzi, W.chart_of_mem j hzj, hinv, H.transition i j z hz]
    ring

theorem lineScale_weight (W : ComplexFibreSmoothWeight 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (u : ℝ) (i) (z : ℂ) :
    (lineScale W H u).weight i z = Real.exp (u * W.chart i z) * H.weight i z := rfl

theorem lineScale_laplacian_log (W : ComplexFibreSmoothWeight 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (u : ℝ) (i : 𝔛.ι) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    chartHeatMetricJetLaplacian (fun w => Real.log ((lineScale W H u).weight i w)) z =
      u * chartHeatMetricJetLaplacian (W.chart i) z +
        chartHeatMetricJetLaplacian (fun w => Real.log (H.weight i w)) z := by
  have hU := (complexFibreLineFrameChart 𝔛 i).open_target
  have hnh := hU.mem_nhds hz
  rw [← chartHeatMetricJetLaplacian_smul_add u
    (((W.chart_contDiffOn i).contDiffAt hnh).of_le (WithTop.coe_le_coe.mpr le_top))
    ((((H.smooth i).contDiffAt hnh).log (H.positive i z hz).ne').of_le
      (WithTop.coe_le_coe.mpr le_top))]
  apply chartHeatMetricJetLaplacian_congr
  filter_upwards [hnh] with w hw
  change Real.log (Real.exp (u * W.chart i w) * H.weight i w) = _
  rw [Real.log_mul (Real.exp_pos _).ne' (H.positive i w hw).ne', Real.log_exp]

variable (P : ComplexFibreFiniteFramePartition 𝔛)

local notation "ρ" => complexFibrePartitionComplexWeightTest 𝔛 P

theorem integrable_chartLaplacian_mul (φ : P.frames → ℂ → ℝ)
    (hφ : ∀ i : P.frames, ContinuousOn (φ i) (complexFibreLineFrameChart 𝔛 i.val).target)
    (i : P.frames) (f : ℂ → ℝ)
    (hf : ContDiffOn ℝ ∞ f (complexFibreLineFrameChart 𝔛 i.val).target) :
    Integrable (fun z => ((φ i z : ℂ) * ρ i z) * (chartHeatMetricJetLaplacian f z : ℂ)) := by
  have hU := (complexFibreLineFrameChart 𝔛 i.val).open_target
  have := integrable_partitionWeightTest_mul P i (g := fun z =>
    (φ i z : ℂ) * (chartHeatMetricJetLaplacian f z : ℂ))
    ((Complex.continuous_ofReal.comp_continuousOn (hφ i)).mul
      (Complex.continuous_ofReal.comp_continuousOn
        (chartHeatMetricJetLaplacian_continuousOn hU hf)))
  refine this.congr (ae_of_all _ fun z => ?_)
  simp only
  ring

/-- `W_{log H_u}(φ) = W_{log H}(φ) + u ∑_i ∫ φ_i ρ_i Δ_eucl f_i`. -/
theorem weightedHeatLineLogIntegral_lineScale (W : ComplexFibreSmoothWeight 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (u : ℝ) (φ : P.frames → ℂ → ℝ)
    (hφ : ∀ i : P.frames, ContinuousOn (φ i) (complexFibreLineFrameChart 𝔛 i.val).target) :
    complexFibreWeightedHeatLineLogIntegral 𝔛 P (lineScale W H u) φ =
      complexFibreWeightedHeatLineLogIntegral 𝔛 P H φ +
        u * W.weightedLaplacianIntegral P φ := by
  unfold complexFibreWeightedHeatLineLogIntegral ComplexFibreSmoothWeight.weightedLaplacianIntegral
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul, ← integral_add
    (integrable_chartLaplacian_mul P φ hφ i _
      ((H.smooth i.val).log fun z hz => (H.positive i.val z hz).ne'))
    ((integrable_chartLaplacian_mul P φ hφ i _ (W.chart_contDiffOn i.val)).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : ρ i z = 0
  · simp [hz]
  · have hzt : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target :=
      (ρ i).tsupport_subset (subset_tsupport _ hz)
    simp only
    rw [lineScale_laplacian_log W H u i.val hzt]
    push_cast
    ring

/-! ### Rescaled weights -/

/-- The weight `c · f`. -/
def scaleWeight (W : ComplexFibreSmoothWeight 𝔛) (c : ℝ) : ComplexFibreSmoothWeight 𝔛 where
  fn p := c * W.fn p
  smooth i := contDiffOn_const.mul (W.smooth i)
  bound := |c| * W.bound
  bound_nonneg := mul_nonneg (abs_nonneg c) W.bound_nonneg
  abs_le p := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (W.abs_le p) (abs_nonneg c)

theorem scaleWeight_chart (W : ComplexFibreSmoothWeight 𝔛) (c : ℝ) (i : 𝔛.ι) (z : ℂ) :
    (scaleWeight W c).chart i z = c * W.chart i z := by
  classical
  unfold ComplexFibreSmoothWeight.chart
  split_ifs <;> simp [scaleWeight]

theorem scaleWeight_charts (W : ComplexFibreSmoothWeight 𝔛) (c : ℝ) :
    (scaleWeight W c).charts P = fun i z => c * W.charts P i z := by
  funext i z
  exact scaleWeight_chart W c i.val z

/-- `e^{f/2}(e^{f/2} A) = e^f A`. -/
theorem conformalArea_scaleWeight_twice (W : ComplexFibreSmoothWeight 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛) :
    (scaleWeight W (1 / 2)).conformalArea ((scaleWeight W (1 / 2)).conformalArea A 1) 1 =
      W.conformalArea A 1 := by
  apply areaDensity_ext
  funext i z
  change Real.exp (1 * (scaleWeight W (1 / 2)).chart i z) *
      (Real.exp (1 * (scaleWeight W (1 / 2)).chart i z) * A.weight i z) =
    Real.exp (1 * W.chart i z) * A.weight i z
  rw [scaleWeight_chart, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Bilinearity of `∑∫ φρΔ_eucl f` under `f ↦ c f`, `φ ↦ d φ`. -/
theorem weightedLaplacianIntegral_scaleWeight (W : ComplexFibreSmoothWeight 𝔛) (c d : ℝ)
    (φ : P.frames → ℂ → ℝ) :
    (scaleWeight W c).weightedLaplacianIntegral P (fun i z => d * φ i z) =
      ((c * d : ℝ) : ℂ) * W.weightedLaplacianIntegral P φ := by
  unfold ComplexFibreSmoothWeight.weightedLaplacianIntegral
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hfun : (scaleWeight W c).chart i.val = fun w => c * W.chart i.val w + 0 := by
    funext w; rw [scaleWeight_chart, add_zero]
  by_cases hz : ρ i z = 0
  · simp [hz]
  · have hzt : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target :=
      (ρ i).tsupport_subset (subset_tsupport _ hz)
    have hnh := (complexFibreLineFrameChart 𝔛 i.val).open_target.mem_nhds hzt
    have hΔ : chartHeatMetricJetLaplacian ((scaleWeight W c).chart i.val) z =
        c * chartHeatMetricJetLaplacian (W.chart i.val) z := by
      rw [hfun, chartHeatMetricJetLaplacian_smul_add c
        (((W.chart_contDiffOn i.val).contDiffAt hnh).of_le (WithTop.coe_le_coe.mpr le_top))
        contDiffAt_const]
      simp [chartHeatMetricJetLaplacian]
    simp only
    rw [hΔ]
    push_cast
    ring

variable (A : ComplexFibreSmoothAreaDensity 𝔛)

/-- Linearity of `∫ φ K dµ` in `φ`. -/
theorem weightedCurvatureIntegral_scale (d : ℝ) (φ : P.frames → ℂ → ℝ) :
    complexFibreWeightedCurvatureIntegral 𝔛 P A (fun i z => d * φ i z) =
      (d : ℂ) * complexFibreWeightedCurvatureIntegral 𝔛 P A φ := by
  unfold complexFibreWeightedCurvatureIntegral
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  push_cast
  ring

/-! ### Spin metrics `H = A^{-1/2}` -/

/-- For the spin metric `H = 1/√A`, the line-log coefficient is the curvature integral:
`W_{log H}(φ) = −½ W_{log A}(φ) = ∫ φ K dµ_A`. -/
theorem weightedHeatLineLogIntegral_of_spin (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (hH : ∀ i z, H.weight i z = 1 / Real.sqrt (A.weight i z)) (φ : P.frames → ℂ → ℝ) :
    complexFibreWeightedHeatLineLogIntegral 𝔛 P H φ =
      complexFibreWeightedCurvatureIntegral 𝔛 P A φ := by
  have hlog : complexFibreWeightedHeatLineLogIntegral 𝔛 P H φ =
      (-(1 / 2 : ℝ) : ℂ) * complexFibreWeightedHeatAreaLogIntegral 𝔛 P A φ := by
    unfold complexFibreWeightedHeatLineLogIntegral complexFibreWeightedHeatAreaLogIntegral
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : ρ i z = 0
    · simp [hz]
    · have hzt : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target :=
        (ρ i).tsupport_subset (subset_tsupport _ hz)
      have hnh := (complexFibreLineFrameChart 𝔛 i.val).open_target.mem_nhds hzt
      have hΔ : chartHeatMetricJetLaplacian (fun w => Real.log (H.weight i.val w)) z =
          -(1 / 2) * chartHeatMetricJetLaplacian (fun w => Real.log (A.weight i.val w)) z := by
        have hc : chartHeatMetricJetLaplacian (fun w => Real.log (H.weight i.val w)) z =
            chartHeatMetricJetLaplacian
              (fun w => -(1 / 2) * Real.log (A.weight i.val w) + 0) z := by
          apply chartHeatMetricJetLaplacian_congr
          filter_upwards [hnh] with w hw
          rw [hH, one_div, Real.log_inv, Real.log_sqrt (A.positive i.val w hw).le, add_zero]
          ring
        rw [hc, chartHeatMetricJetLaplacian_smul_add (-(1 / 2))
          ((((A.smooth i.val).contDiffAt hnh).log (A.positive i.val z hzt).ne').of_le
            (WithTop.coe_le_coe.mpr le_top)) contDiffAt_const]
        simp [chartHeatMetricJetLaplacian]
      simp only
      rw [hΔ]
      push_cast
      ring
  rw [hlog, complexFibreWeightedHeatAreaLogIntegral_eq_curvature]
  push_cast
  ring

end ArithCoh.Archimedean.AtlasPort.SpinPolyakov
