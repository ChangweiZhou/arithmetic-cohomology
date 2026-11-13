module

public import RequestProject.Jorgenson.JoLu.ScalarSplit
public import RequestProject.Jorgenson.Gluing.SpectralResidualArea

/-!
# C2, residual R1: the matched capped base areas split with a common divergent excess

`CapVolSplit p Lcap` (`JoLu/ScalarSplit`) asks for `E n → +∞` with
`vol(mcapᵢ) = vol(Xᵢ, Aᵢ) + E n` for both members. This file proves it for every cap-length
sequence `Lcap → +∞` (`capVolSplit_of_tendsto`).

* **Area localization** (`vol_conformal_two`, any atlas): for a weight `W` supported in two
  disjoint chart sources `e₁, e₂`,
  `vol(e^W A) = vol(A) + Σⱼ ∫ (e^{W_{eⱼ}} − 1) A_{eⱼ} dz`.
  Proof: area is partition independent (`spectralInvariants_partition_indep`); in the localized
  partition of `PairPolyakov` the chart weights are `1` on the marked charts and `0` elsewhere
  wherever `W ≠ 0` (`localizedPartition_mul_chart`).
* **Cap excess** `capExcess a δ = ∫ (e^{matchedCapChartFn a δ} − 1) a dz = ∫_{|z|<1} (capped − a)`.
  It depends only on the background on the unit disk (`capExcess_congr`), so a matched pair has
  the *same* excess (both marked disks matched, same cap profile): no constant offset appears.
* **Divergence**: the capped density is the flat cylinder `|z|⁻²` on `√2 δ ≤ |z| ≤ ¼`, whose area is
  `2π log(1/(4√2 δ))` (`annulus_integral`), so
  `capExcess a (capRadius L) ≥ π L − const` (`capExcess_tendsto`).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.JoLu.VolSplit

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.DirichletCancel
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.JoLu

/-! ### The flat annulus -/

/-- The closed annulus `{r ≤ |z| ≤ R}`. -/
def annulus (r R : ℝ) : Set ℂ := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}

theorem annulus_isClosed (r R : ℝ) : IsClosed (annulus r R) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

theorem annulus_isCompact (r R : ℝ) : IsCompact (annulus r R) :=
  Metric.isCompact_of_isClosed_isBounded (annulus_isClosed r R)
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun z hz => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.2)

/-- The flat cylinder density `|z|⁻²` on the annulus, `0` off it. -/
def annulusDensity (r R : ℝ) : ℂ → ℝ := (annulus r R).indicator fun z => (‖z‖ ^ 2)⁻¹

theorem annulusDensity_integrable {r R : ℝ} (hr : 0 < r) : Integrable (annulusDensity r R) := by
  refine (ContinuousOn.integrableOn_compact (annulus_isCompact r R) ?_).integrable_indicator
    (annulus_isClosed r R).measurableSet
  refine ((continuous_norm.pow 2).continuousOn).inv₀ fun z hz => ?_
  exact pow_ne_zero _ (ne_of_gt (hr.trans_le hz.1))

/-- **Area of the flat annulus**: `∫_{r ≤ |z| ≤ R} |z|⁻² = 2π log(R/r)`. -/
theorem annulus_integral {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∫ z : ℂ, annulusDensity r R z = 2 * Real.pi * Real.log (R / r) := by
  have he : annulusDensity r R = fun z : ℂ =>
      (fun y : ℝ => if r ≤ y ∧ y ≤ R then (y ^ 2)⁻¹ else 0) ‖z‖ := by
    funext z
    simp only [annulusDensity, indicator, annulus, mem_setOf_eq]
  rw [he]
  have h := integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun y : ℝ => if r ≤ y ∧ y ≤ R then (y ^ 2)⁻¹ else 0)
  rw [h]
  have hball : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  rw [hball, Complex.finrank_real_complex]
  have hin : (∫ y in Ioi (0 : ℝ), y ^ (2 - 1) • (if r ≤ y ∧ y ≤ R then (y ^ 2)⁻¹ else 0)) =
      ∫ y in Icc r R, y⁻¹ := by
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ioi]
    congr 1
    funext y
    simp only [indicator, mem_Ioi, mem_Icc, smul_eq_mul]
    by_cases hy : r ≤ y ∧ y ≤ R
    · have hy0 : 0 < y := hr.trans_le hy.1
      simp only [hy0, if_true, hy, and_self]
      field_simp
      norm_num
    · simp only [hy, if_false, mul_zero]
      split_ifs <;> rfl
  rw [hin, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrR,
    integral_inv_of_pos hr (hr.trans_le hrR)]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-! ### Area localization on any atlas -/

section Generic

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

/-- The area does not depend on the partition. -/
theorem vol_partition_indep (P P' : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) :
    Lemma62Surface.vol 𝔛 P A = Lemma62Surface.vol 𝔛 P' A :=
  (AtlasIndependence.spectralInvariants_partition_indep P P' (A := A) (A' := A) (H := H)
    (H' := H) (fun _ _ _ => rfl) (fun _ _ _ => rfl)).2.2.1

open scoped Classical in
/-- In a localized partition, the chart weight times `e^W − 1` is `[k ∈ J](e^W − 1)`. -/
theorem localized_mul_expSub (P : ComplexFibreFiniteFramePartition 𝔛) (J : Finset 𝔛.ι)
    (ψ : 𝔛.ι → 𝔐 → ℝ) (hψ : LocalizingFamily J ψ) (W : ComplexFibreSmoothWeight 𝔛)
    (hW : ∀ p, W.fn p ≠ 0 → ∑ j ∈ J, ψ j p = 1)
    (hWj : ∀ j ∈ J, ∀ p ∈ (complexFibreLineFrameChart 𝔛 j).source, W.fn p ≠ 0 → ψ j p = 1)
    (k : (localizedPartition P J ψ hψ).frames) (z : ℂ) :
    complexFibrePartitionChartWeight 𝔛 (localizedPartition P J ψ hψ) k z *
        (Real.exp (W.chart k.val z) - 1) =
      if k.val ∈ J then Real.exp (W.chart k.val z) - 1 else 0 := by
  have h := localizedPartition_mul_chart P J ψ hψ W hW hWj k z
  by_cases h0 : W.chart k.val z = 0
  · simp [h0]
  · by_cases hk : k.val ∈ J
    · rw [if_pos hk] at h
      rw [if_pos hk]
      have h1 : complexFibrePartitionChartWeight 𝔛 (localizedPartition P J ψ hψ) k z = 1 :=
        mul_right_cancel₀ h0 (h.trans (one_mul _).symm)
      rw [h1, one_mul]
    · rw [if_neg hk] at h
      rw [if_neg hk]
      rcases mul_eq_zero.1 h with h1 | h1
      · rw [h1, zero_mul]
      · exact absurd h1 h0

/-- **Area localization (two charts).** For a weight supported in two disjoint chart sources,
`vol(e^W A) = vol(A) + Σⱼ ∫ (e^{W_{eⱼ}} − 1) A_{eⱼ}`. -/
theorem vol_conformal_two (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (W : ComplexFibreSmoothWeight 𝔛) {e₁ e₂ : 𝔛.ι} (hne : e₁ ≠ e₂)
    (hdis : Disjoint (complexFibreLineFrameChart 𝔛 e₁).source
      (complexFibreLineFrameChart 𝔛 e₂).source)
    (hW : tsupport W.fn ⊆ (complexFibreLineFrameChart 𝔛 e₁).source ∪
      (complexFibreLineFrameChart 𝔛 e₂).source) :
    Lemma62Surface.vol 𝔛 P (W.conformalArea A 1) = Lemma62Surface.vol 𝔛 P A +
      ((∫ z, (Real.exp (W.chart e₁ z) - 1) * A.weight e₁ z) +
        ∫ z, (Real.exp (W.chart e₂ z) - 1) * A.weight e₂ z) := by
  classical
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_localizing_two W hne hdis hW
  rw [vol_partition_indep P (localizedPartition P {e₁, e₂} ψ hψ) _ H,
    vol_partition_indep P (localizedPartition P {e₁, e₂} ψ hψ) A H]
  unfold Lemma62Surface.vol
  rw [SpectralInputs.complexFibrePartitionHeatAreaIntegral_re_eq,
    SpectralInputs.complexFibrePartitionHeatAreaIntegral_re_eq]
  set P' := localizedPartition P {e₁, e₂} ψ hψ
  have hk : ∀ k : P'.frames,
      ∫ z, SpectralInputs.areaIntegrand 𝔛 P' (W.conformalArea A 1) k z =
        (∫ z, SpectralInputs.areaIntegrand 𝔛 P' A k z) +
          if k.val ∈ ({e₁, e₂} : Finset 𝔛.ι) then
            ∫ z, (Real.exp (W.chart k.val z) - 1) * A.weight k.val z else 0 := by
    intro k
    rw [← sub_eq_iff_eq_add', ← integral_sub
      ((SpectralInputs.areaIntegrand_continuous 𝔛 P' _ k).integrable_of_hasCompactSupport
        (SpectralInputs.areaIntegrand_hasCompactSupport 𝔛 P' _ k))
      ((SpectralInputs.areaIntegrand_continuous 𝔛 P' _ k).integrable_of_hasCompactSupport
        (SpectralInputs.areaIntegrand_hasCompactSupport 𝔛 P' _ k))]
    have hf : (fun z => SpectralInputs.areaIntegrand 𝔛 P' (W.conformalArea A 1) k z -
        SpectralInputs.areaIntegrand 𝔛 P' A k z) = fun z =>
          if k.val ∈ ({e₁, e₂} : Finset 𝔛.ι) then
            (Real.exp (W.chart k.val z) - 1) * A.weight k.val z else 0 := by
      funext z
      have hl := localized_mul_expSub P {e₁, e₂} ψ hψ W h1 h2 k z
      simp only [SpectralInputs.areaIntegrand, ComplexFibreSmoothWeight.conformalArea, one_mul]
      calc complexFibrePartitionChartWeight 𝔛 P' k z *
              (Real.exp (W.chart k.val z) * A.weight k.val z) -
            complexFibrePartitionChartWeight 𝔛 P' k z * A.weight k.val z =
          (complexFibrePartitionChartWeight 𝔛 P' k z * (Real.exp (W.chart k.val z) - 1)) *
            A.weight k.val z := by ring
        _ = _ := by
          rw [hl]
          split_ifs <;> simp
    rw [hf]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib]
  congr 1
  change ∑ k : ↥(({e₁, e₂} : Finset 𝔛.ι) ∪ P.frames), _ = _
  rw [Finset.sum_coe_sort (({e₁, e₂} : Finset 𝔛.ι) ∪ P.frames)
    (fun k => if k ∈ ({e₁, e₂} : Finset 𝔛.ι) then
      ∫ z, (Real.exp (W.chart k z) - 1) * A.weight k z else 0),
    Finset.sum_ite_mem, Finset.union_inter_cancel_left, Finset.sum_pair hne]

end Generic

/-! ### The cap excess -/

/-- **The cap excess** of one marked disk: `∫ (e^{Φ} − 1) a dz` for the matched capping weight
`Φ = matchedCapChartFn a δ`, i.e. `∫_{|z|<1} (matchedCappedDensity a δ − a) dz`. -/
def capExcess (a : ℂ → ℝ) (δ : ℝ) : ℝ :=
  ∫ z, (Real.exp (matchedCapChartFn a δ z) - 1) * a z

theorem matchedCapChartFn_of_not_mem (a : ℂ → ℝ) (δ : ℝ) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : matchedCapChartFn a δ z = 0 := by
  simp [matchedCapChartFn, hz]

/-- **Locality of the excess**: it only depends on the background on the unit disk. -/
theorem capExcess_congr {a a' : ℂ → ℝ} (δ : ℝ) (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, a z = a' z) :
    capExcess a δ = capExcess a' δ := by
  unfold capExcess
  rw [matchedCapChartFn_congr δ h]
  congr 1
  funext z
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [h z hz]
  · simp [matchedCapChartFn_of_not_mem a' δ hz]

section Excess

variable {a : ℂ → ℝ} {δ : ℝ}

theorem capExcess_integrand_continuous (hδ : 0 < δ) (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 1))
    (hp : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a z) :
    Continuous (fun z => (Real.exp (matchedCapChartFn a δ z) - 1) * a z) := by
  have hc := matchedCapChartFn_contDiff a hδ ha hp
  have hsupp : tsupport (fun z => Real.exp (matchedCapChartFn a δ z) - 1) ⊆
      tsupport (matchedCapChartFn a δ) := by
    refine closure_mono fun z hz => ?_
    intro h0
    apply hz
    simp [h0]
  exact AtlasPort.chartSupportedRealProduct_continuous (Ω := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩)
    ((Real.continuous_exp.comp hc.continuous).sub continuous_const)
    (hsupp.trans ((matchedCapChartFn_tsupport_subset a δ).trans closedBall_half_subset_ball))
    ha.continuousOn

theorem capExcess_integrand_hasCompactSupport :
    HasCompactSupport (fun z => (Real.exp (matchedCapChartFn a δ z) - 1) * a z) := by
  refine HasCompactSupport.mul_right ?_
  refine (matchedCapChartFn_hasCompactSupport a δ).mono fun z hz h0 => hz ?_
  simp [h0]

/-- Pointwise lower bound: the excess integrand dominates the flat cylinder on
`√2 δ ≤ |z| ≤ ¼` minus the background on `|z| ≤ ½`. -/
theorem capExcess_integrand_ge (hδ : 0 < δ) (hp : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a z)
    (z : ℂ) :
    annulusDensity (Real.sqrt 2 * δ) (1 / 4) z -
        (Metric.closedBall (0 : ℂ) (1 / 2)).indicator a z ≤
      (Real.exp (matchedCapChartFn a δ z) - 1) * a z := by
  classical
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · have hpz := hp z hz
    have hm := matchedCappedDensity_pos a hδ hpz
    have hf : matchedCapChartFn a δ z = Real.log (matchedCappedDensity a δ z / a z) := by
      simp [matchedCapChartFn, hz]
    have hlhs : (Real.exp (matchedCapChartFn a δ z) - 1) * a z =
        (1 - logCut z) * (capProfile' δ z - a z) := by
      rw [hf, Real.exp_log (div_pos hm hpz)]
      unfold matchedCappedDensity
      field_simp
      ring
    rw [hlhs]
    have hlc := logCut_mem z
    have hcp := capProfile'_pos hδ z
    by_cases hh : ‖z‖ ≤ 1 / 2
    · have hi : (Metric.closedBall (0 : ℂ) (1 / 2)).indicator a z = a z :=
        indicator_of_mem (by simpa [Metric.mem_closedBall, dist_zero_right] using hh) a
      rw [hi]
      have hann : annulusDensity (Real.sqrt 2 * δ) (1 / 4) z ≤ (1 - logCut z) * capProfile' δ z := by
        unfold annulusDensity
        by_cases ha : z ∈ annulus (Real.sqrt 2 * δ) (1 / 4)
        · rw [indicator_of_mem ha]
          have h1 : logCut z = 0 := logCut_inner ha.2
          have h2 : 2 * δ ^ 2 ≤ ‖z‖ ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) ha.1 2
            rw [mul_pow, Real.sq_sqrt (by norm_num)] at this
            exact this
          rw [h1, capProfile'_cylinder hδ h2]
          simp
        · rw [indicator_of_notMem ha]
          exact mul_nonneg (by linarith) hcp.le
      nlinarith
    · push_neg at hh
      have h1 : logCut z = 1 := logCut_outer hh.le
      have hi : (Metric.closedBall (0 : ℂ) (1 / 2)).indicator a z = 0 :=
        indicator_of_notMem (by simpa [Metric.mem_closedBall, dist_zero_right] using hh) a
      have hann : annulusDensity (Real.sqrt 2 * δ) (1 / 4) z = 0 := by
        refine indicator_of_notMem (fun ha => ?_) _
        have := ha.2
        linarith
      rw [hi, hann, h1]
      simp
  · have hn : 1 ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hi : (Metric.closedBall (0 : ℂ) (1 / 2)).indicator a z = 0 :=
      indicator_of_notMem (by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le]; linarith) a
    have hann : annulusDensity (Real.sqrt 2 * δ) (1 / 4) z = 0 := by
      refine indicator_of_notMem (fun ha => ?_) _
      have := ha.2
      linarith
    rw [hi, hann, matchedCapChartFn_of_not_mem a δ hz]
    simp

/-- **Lower bound for the excess**: `capExcess a δ ≥ 2π log(1/(4√2 δ)) − ∫_{|z|≤½} a`. -/
theorem capExcess_ge (hδ : 0 < δ) (hδ' : Real.sqrt 2 * δ ≤ 1 / 4)
    (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 1)) (hp : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a z) :
    2 * Real.pi * Real.log ((1 / 4) / (Real.sqrt 2 * δ)) -
        ∫ z, (Metric.closedBall (0 : ℂ) (1 / 2)).indicator a z ≤ capExcess a δ := by
  have hr : 0 < Real.sqrt 2 * δ := mul_pos (by positivity) hδ
  have hind : Integrable ((Metric.closedBall (0 : ℂ) (1 / 2)).indicator a) :=
    ((ha.continuousOn.mono closedBall_half_subset_ball).integrableOn_compact
      (isCompact_closedBall _ _)).integrable_indicator Metric.isClosed_closedBall.measurableSet
  rw [← annulus_integral hr hδ', ← integral_sub (annulusDensity_integrable hr) hind]
  exact integral_mono ((annulusDensity_integrable hr).sub hind)
    ((capExcess_integrand_continuous hδ ha hp).integrable_of_hasCompactSupport
      capExcess_integrand_hasCompactSupport) (capExcess_integrand_ge hδ hp)

theorem log_capRadius (L : ℝ) :
    Real.log ((1 / 4) / (Real.sqrt 2 * capRadius L)) = L / 2 - Real.log (Real.sqrt 2) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have he : (1 / 4) / (Real.sqrt 2 * capRadius L) = Real.exp (L / 2) / Real.sqrt 2 := by
    unfold capRadius
    rw [show -L / 2 = -(L / 2) by ring, Real.exp_neg]
    have := Real.exp_pos (L / 2)
    field_simp
  rw [he, Real.log_div (Real.exp_pos _).ne' hs.ne', Real.log_exp]

/-- **The cap excess diverges** as the cap length `L → ∞` (`δ = capRadius L → 0`). -/
theorem capExcess_tendsto (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 1))
    (hp : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a z) :
    Tendsto (fun L => capExcess a (capRadius L)) atTop atTop := by
  set C := ∫ z, (Metric.closedBall (0 : ℂ) (1 / 2)).indicator a z
  have hlin : Tendsto (fun L : ℝ => 2 * Real.pi * (L / 2 - Real.log (Real.sqrt 2)) - C) atTop
      atTop := by
    have h1 : Tendsto (fun L : ℝ => L / 2 - Real.log (Real.sqrt 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const (by norm_num))
    exact tendsto_atTop_add_const_right _ _ (h1.const_mul_atTop (by positivity))
  refine tendsto_atTop_mono' atTop ?_ hlin
  have hexp : Tendsto (fun L : ℝ => Real.exp (-L / 2)) atTop (𝓝 0) := by
    have : Tendsto (fun L : ℝ => -L / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot).atBot_div_const (by norm_num)
    exact Real.tendsto_exp_atBot.comp this
  filter_upwards [hexp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with L hL
  have hδ := capRadius_pos L
  have hδ' : Real.sqrt 2 * capRadius L ≤ 1 / 4 := by
    have hs : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    unfold capRadius
    have := Real.exp_pos (-L / 2)
    nlinarith
  have h := capExcess_ge hδ hδ' ha hp
  rw [log_capRadius] at h
  exact h

end Excess

/-! ### The matched capped base -/

section Base

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

/-- **Area of the matched capped base** = base area + the two cap excesses. -/
theorem matchedCappedBase_vol_eq (L : ℝ) :
    Lemma62Surface.vol (CitedInputs.baseLineAtlas S hcharts A)
        (CitedInputs.basePartition S hcharts A)
        ((matchedCappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L).conformalArea
          (CitedInputs.baseArea S hcharts A) 1) =
      Lemma62Surface.vol (CitedInputs.baseLineAtlas S hcharts A)
          (CitedInputs.basePartition S hcharts A) (CitedInputs.baseArea S hcharts A) +
        (capExcess (A.weight ⟨S.chart e₁, hcharts e₁⟩) (capRadius L) +
          capExcess (A.weight ⟨S.chart e₂, hcharts e₂⟩) (capRadius L)) := by
  rw [vol_conformal_two _ _ (CitedInputs.baseUnitMetric S hcharts A) _
    (marked_ne B S e₁ e₂ he₁ he₂) (marked_disjoint B S e₁ e₂ he₁ he₂)
    (matchedCappedBaseWeightScalar_tsupport_subset B S hcharts A e₁ e₂ he₁ he₂ L),
    matchedCappedBaseWeightScalar_chart_first, matchedCappedBaseWeightScalar_chart_second]
  rfl

include he₁ he₂ in
/-- The two cap excesses of a base diverge with the cap length. -/
theorem baseCapExcess_tendsto {Lcap : ℕ → ℝ} (hL : Tendsto Lcap atTop atTop) :
    Tendsto (fun n => capExcess (A.weight ⟨S.chart e₁, hcharts e₁⟩) (capRadius (Lcap n)) +
      capExcess (A.weight ⟨S.chart e₂, hcharts e₂⟩) (capRadius (Lcap n))) atTop atTop :=
  Tendsto.atTop_add_atTop
    ((capExcess_tendsto (baseMetric_marked_smooth A (hcharts e₁) (marked_first_disk B S e₁ he₁))
      (baseMetric_marked_pos A (hcharts e₁) (marked_first_disk B S e₁ he₁))).comp hL)
    ((capExcess_tendsto (baseMetric_marked_smooth A (hcharts e₂) (marked_second_disk B S e₂ he₂))
      (baseMetric_marked_pos A (hcharts e₂) (marked_second_disk B S e₂ he₂))).comp hL)

end Base

/-! ### R1 on a geometric pair -/

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀)

/-- The common cap excess of the pair (read on member 1). -/
def pairCapExcess (L : ℝ) : ℝ :=
  capExcess (p.A₁.weight ⟨p.S₁.chart p.e₁₁, p.hcharts₁ p.e₁₁⟩) (capRadius L) +
    capExcess (p.A₁.weight ⟨p.S₁.chart p.e₂₁, p.hcharts₁ p.e₂₁⟩) (capRadius L)

theorem mcapVol₁_eq (L : ℝ) : mcapVol₁ p L = baseVol₁ p + pairCapExcess p L :=
  matchedCappedBase_vol_eq p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ L

/-- Member 0 has the same excess: its marked disks carry the same background. -/
theorem mcapVol₀_eq (L : ℝ) : mcapVol₀ p L = baseVol₀ p + pairCapExcess p L := by
  have h := baseMarked_eq_of_matched p.B₁ p.S₁ p.hcharts₁ p.A₁ p.B₀ p.S₀ p.hcharts₀ p.A₀
    p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ p.matched
  rw [mcapVol₀, matchedCappedBase_vol_eq p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ L,
    pairCapExcess,
    capExcess_congr _ fun z hz => (h.1 z (Metric.ball_subset_closedBall hz)).symm,
    capExcess_congr _ fun z hz => (h.2 z (Metric.ball_subset_closedBall hz)).symm]
  rfl

/-- **R1: `CapVolSplit p Lcap` for every cap-length sequence `Lcap → ∞`.** -/
theorem capVolSplit_of_tendsto {Lcap : ℕ → ℝ} (hL : Tendsto Lcap atTop atTop) :
    CapVolSplit p Lcap :=
  ⟨fun n => pairCapExcess p (Lcap n),
    baseCapExcess_tendsto p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ hL,
    fun n => ⟨mcapVol₁_eq p (Lcap n), mcapVol₀_eq p (Lcap n)⟩⟩

end Pair

end ArithCoh.Jorgenson.JoLu.VolSplit
