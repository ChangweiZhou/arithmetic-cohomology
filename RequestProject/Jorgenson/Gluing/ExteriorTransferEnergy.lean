module

public import RequestProject.Jorgenson.Gluing.ExteriorTransferFamily
public import RequestProject.Jorgenson.Surface.AtlasPort.ChartJacobian

/-!
# The exterior transfer, part 11: equal outside energies (`q_eq`, `m_eq`) (T5/T6)

**`outside_identity`** (abstract): for density families `Dc` (base) and `Df` (fibre) with the
Jacobian law, vanishing off the targets, and agreeing on the metric exterior, at the first end
(`ρ₂ ≤ |u| < 1`) and at the second end through `w ↦ τ/w` (`|τ|/ρ₁ ≤ |w| < 1`,
`Dc(w) = |τ/w²|² Df(τ/w)`), the base total minus the two cap-disk integrals
(radii `ρ₂`, `|τ|/ρ₁`) equals the fibre total minus the annulus integral `ρ₁ < |z| ≤ ρ₂`.

Proof: both totals are read with the matched families `baseFam`, `fibFam` (partition
independence, `familyIntegral_eq`); the exterior weights cancel termwise, and the neck weight
`χ_N` splits into the two ends: the first is the cap-`e₁` integral (up to the null circle
`|u| = ρ₂`), the second is the cap-`e₂` integral after the change of variables `z = τ/w`.

`transfer_q_eq`, `transfer_m_eq`: the two energy fields of `ExteriorSmoothTransfer`.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold Real
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus
open ArithCoh.Archimedean.AtlasPort.AtlasIndependence
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Gluing.ExteriorIso ArithCoh.Jorgenson.Gluing.CollarDtN

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorTransfer

/-! ### Generic measure facts -/

theorem integral_closedBall_eq_ball (g : ℂ → ℝ) (r : ℝ) :
    ∫ z, (closedBall (0 : ℂ) r).indicator g z = ∫ z, (ball (0 : ℂ) r).indicator g z := by
  apply integral_congr_ae
  have hnull : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ sphere (0 : ℂ) r :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume 0 r)
  filter_upwards [hnull] with z hz
  by_cases h : z ∈ ball (0 : ℂ) r
  · rw [indicator_of_mem (ball_subset_closedBall h), indicator_of_mem h]
  · have h' : z ∉ closedBall (0 : ℂ) r := by
      intro hc
      rcases (mem_closedBall.1 hc).lt_or_eq with hlt | heq
      · exact h (mem_ball.2 hlt)
      · exact hz (mem_sphere.2 heq)
    rw [indicator_of_notMem h', indicator_of_notMem h]

/-- `∫ (ball r)ᶜ ψ D = ∫ ψ D − ∫_{ball r} D` when `ψ = 1` on the ball. -/
theorem integral_compl_ball {ψ D : ℂ → ℝ} {r : ℝ} (hint : Integrable fun z => ψ z * D z)
    (hψ : ∀ z ∈ ball (0 : ℂ) r, ψ z = 1) :
    ∫ z, (ball (0 : ℂ) r)ᶜ.indicator (fun z => ψ z * D z) z =
      (∫ z, ψ z * D z) - ∫ z, (ball (0 : ℂ) r).indicator D z := by
  have h1 := integral_add_compl (μ := (volume : Measure ℂ)) (s := ball (0 : ℂ) r)
    measurableSet_ball hint
  have h2 : ∫ z, (ball (0 : ℂ) r).indicator D z =
      ∫ z in ball (0 : ℂ) r, ψ z * D z := by
    rw [← integral_indicator measurableSet_ball]
    congr 1; funext z
    by_cases h : z ∈ ball (0 : ℂ) r
    · rw [indicator_of_mem h, indicator_of_mem h, hψ z h, one_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  rw [h2, integral_indicator measurableSet_ball.compl]
  linarith

/-- The change of variables `z = t/w` for an integral over the image of a set. -/
theorem integral_image_inv (t : ℂ) (ht : t ≠ 0) {s : Set ℂ} (hs : MeasurableSet s)
    (hs0 : ∀ w ∈ s, w ≠ 0) (g : ℂ → ℝ) :
    ∫ z in (fun w => t / w) '' s, g z =
      ∫ w in s, Complex.normSq (t / w ^ 2) * g (t / w) := by
  have hf : ∀ w ∈ s, HasFDerivWithinAt (fun w => t / w)
      ((-(t / w ^ 2)) • (1 : ℂ →L[ℝ] ℂ)) s w := by
    intro w hw
    have hd : HasDerivAt (fun w : ℂ => t / w) (-(t / w ^ 2)) w := by
      have := (hasDerivAt_inv (hs0 w hw)).const_mul t
      simpa [div_eq_mul_inv, mul_neg] using this
    exact hd.complexToReal_fderiv.hasFDerivWithinAt
  have hinj : InjOn (fun w => t / w) s := by
    intro w₁ h₁ w₂ h₂ he
    have := hs0 w₁ h₁; have := hs0 w₂ h₂
    simp only at he
    field_simp at he
    exact he.symm
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hs hf hinj g
  simp only [complexScalar_real_det, abs_of_nonneg (Complex.normSq_nonneg _), smul_eq_mul,
    Complex.normSq_neg] at h
  exact h

section Energy

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P))
  (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
  (Dc : S.ι → ℂ → ℝ) (Df : S.ι ⊕ Unit → ℂ → ℝ)
  (hDc : DensityLaw (spinLineAtlas P) Dc)
  (hDf : DensityLaw (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Df)

/-! ### The chart weights of the two families -/

theorem baseFam_chartWeight_first (z : ℂ) :
    (baseFam B S P e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inr false) z = capBump z := by
  by_cases hz : z ∈ (complexFibreLineFrameChart (spinLineAtlas P) e₁).target
  · rw [ChartWeightFamily.chartWeight_apply _ hz]
    change chartExtend (spinLineAtlas P) e₁ capBump
      ((complexFibreLineFrameChart (spinLineAtlas P) e₁).symm z) = _
    rw [chartExtend_of_mem _ _ ((complexFibreLineFrameChart (spinLineAtlas P) e₁).map_target hz),
      (complexFibreLineFrameChart (spinLineAtlas P) e₁).right_inv hz]
  · rw [ChartWeightFamily.chartWeight_of_not_mem _ hz]
    exact (image_eq_zero_of_notMem_tsupport fun h => hz (capBump_sub_first B S P e₁ he₁ h)).symm

theorem baseFam_chartWeight_second (z : ℂ) :
    (baseFam B S P e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inr true) z = capBump z := by
  by_cases hz : z ∈ (complexFibreLineFrameChart (spinLineAtlas P) e₂).target
  · rw [ChartWeightFamily.chartWeight_apply _ hz]
    change chartExtend (spinLineAtlas P) e₂ capBump
      ((complexFibreLineFrameChart (spinLineAtlas P) e₂).symm z) = _
    rw [chartExtend_of_mem _ _ ((complexFibreLineFrameChart (spinLineAtlas P) e₂).map_target hz),
      (complexFibreLineFrameChart (spinLineAtlas P) e₂).right_inv hz]
  · rw [ChartWeightFamily.chartWeight_of_not_mem _ hz]
    exact (image_eq_zero_of_notMem_tsupport fun h => hz (capBump_sub_second B S P e₂ he₂ h)).symm

/-- The neck weight read in the neck chart. -/
abbrev neckW (z : ℂ) : ℝ :=
  (fibFam B τ S P e₁ e₂ he₁ he₂ hcharts Pc).chartWeight (Sum.inr ()) z

theorem neckW_of_neck {z : ℂ} (hz : z ∈ τ.neck) :
    neckW B τ S P e₁ e₂ he₁ he₂ hcharts Pc z =
      if 1 / 4 < ‖z‖ then capBump z else if 1 / 4 < ‖τ.value / z‖ then capBump (τ.value / z)
        else 1 := by
  have ht : z ∈ (complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (Sum.inr ())).target := by
    change z ∈ (differentialChart B τ S (Sum.inr ())).target
    rw [inr_target]; exact hz
  rw [neckW, ChartWeightFamily.chartWeight_apply _ ht]
  change chiN B τ S P e₁ e₂ Pc ((differentialChart B τ S (Sum.inr ())).symm z) = _
  rw [inr_symm B τ S hz, chiN_neck B τ S P e₁ e₂ he₁ he₂ Pc ⟨z, hz⟩]

theorem neckW_off {z : ℂ} (hz : z ∉ τ.neck) : neckW B τ S P e₁ e₂ he₁ he₂ hcharts Pc z = 0 := by
  apply ChartWeightFamily.chartWeight_of_not_mem
  change z ∉ (differentialChart B τ S (Sum.inr ())).target
  rw [inr_target]; exact hz

include h₁ h₁₂ h₂ in
theorem neckW_first {z : ℂ} (hz : ρ₂ < ‖z‖) : neckW B τ S P e₁ e₂ he₁ he₂ hcharts Pc z = capBump z := by
  have ht := norm_pos_iff.mpr τ.nonzero
  by_cases hn : z ∈ τ.neck
  · rw [neckW_of_neck B τ S P e₁ e₂ he₁ he₂ hcharts Pc hn]
    split_ifs with ha hb
    · rfl
    · exfalso
      have hz0 : 0 < ‖z‖ := by linarith
      rw [norm_div, lt_div_iff₀ hz0] at hb
      linarith
    · exact (capBump_one (by linarith)).symm
  · rw [neckW_off B τ S P e₁ e₂ he₁ he₂ hcharts Pc hn]
    have h1 : 1 ≤ ‖z‖ := by
      by_contra h
      exact hn ⟨by linarith, by linarith⟩
    exact (capBump_zero (by linarith)).symm

include h₁ h₁₂ h₂ in
theorem neckW_second {z : ℂ} (hz : z ∈ τ.neck) (hz1 : ‖z‖ ≤ ρ₁) :
    neckW B τ S P e₁ e₂ he₁ he₂ hcharts Pc z = capBump (τ.value / z) := by
  rw [neckW_of_neck B τ S P e₁ e₂ he₁ he₂ hcharts Pc hz]
  split_ifs with ha hb
  · exfalso; linarith
  · rfl
  · have hz0 : 0 < ‖z‖ := (norm_nonneg _).trans_lt hz.1
    refine (capBump_one ?_).symm
    linarith [le_of_not_gt hb]

include h₁ h₁₂ h₂ in
theorem neckW_ann {z : ℂ} (hz : z ∈ annRegion ρ₁ ρ₂) : neckW B τ S P e₁ e₂ he₁ he₂ hcharts Pc z = 1 := by
  have ht := norm_pos_iff.mpr τ.nonzero
  have hz1 : ρ₁ < ‖z‖ := hz.1
  have hz2 : ‖z‖ ≤ ρ₂ := hz.2
  have hn : z ∈ τ.neck := ⟨by linarith, by linarith⟩
  rw [neckW_of_neck B τ S P e₁ e₂ he₁ he₂ hcharts Pc hn]
  have hz0 : 0 < ‖z‖ := by linarith
  have hw : ‖τ.value / z‖ < 1 / 4 := by
    rw [norm_div, div_lt_iff₀ hz0]; linarith
  rw [if_neg (by linarith), if_neg (by linarith)]

/-! ### Integrability -/

include he₁ hDc in
theorem bump_first_integrable : Integrable fun z => capBump z * Dc e₁ z := by
  have hc : Continuous fun z => capBump z * Dc e₁ z :=
    chartSupportedRealProduct_continuous (Ω := ⟨_, (complexFibreLineFrameChart (spinLineAtlas P)
      e₁).open_target⟩) capBump_contDiff.continuous (capBump_sub_first B S P e₁ he₁)
      (hDc.continuousOn e₁)
  exact hc.integrable_of_hasCompactSupport capBump_hasCompactSupport.mul_right

include he₂ hDc in
theorem bump_second_integrable : Integrable fun z => capBump z * Dc e₂ z := by
  have hc : Continuous fun z => capBump z * Dc e₂ z :=
    chartSupportedRealProduct_continuous (Ω := ⟨_, (complexFibreLineFrameChart (spinLineAtlas P)
      e₂).open_target⟩) capBump_contDiff.continuous (capBump_sub_second B S P e₂ he₂)
      (hDc.continuousOn e₂)
  exact hc.integrable_of_hasCompactSupport capBump_hasCompactSupport.mul_right

include hDf in
theorem neckW_integrable :
    Integrable fun z => neckW B τ S P e₁ e₂ he₁ he₂ hcharts Pc z * Df (Sum.inr ()) z := by
  set F := fibFam B τ S P e₁ e₂ he₁ he₂ hcharts Pc
  have hc : Continuous fun z => F.chartWeight (Sum.inr ()) z * Df (Sum.inr ()) z :=
    chartSupportedRealProduct_continuous (Ω := ⟨_, (complexFibreLineFrameChart
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ())).open_target⟩)
      (F.chartWeight_continuous (Sum.inr ()))
      ((F.chartWeight_tsupport _).trans (F.chartCompact_subset _)) (hDf.continuousOn _)
  exact hc.integrable_of_hasCompactSupport (F.chartWeight_hasCompactSupport _).mul_right

/-! ### The exterior terms -/

theorem exterior_term
    (hDc0 : ∀ c z, z ∉ (S.chart c).target → Dc c z = 0)
    (ha : ∀ c z, z ∈ metricExteriorCoords B S c → Df (Sum.inl c) z = Dc c z) (k : Pc.frames) :
    (∫ z, (fibFam B τ S P e₁ e₂ he₁ he₂ hcharts Pc).chartWeight (Sum.inl k) z *
        Df (Sum.inl k.val) z) =
      ∫ z, (baseFam B S P e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inl k) z * Dc k.val z := by
  congr 1; funext z
  set c := k.val
  by_cases hz : z ∈ (differentialChart B τ S (Sum.inl c)).target
  · obtain ⟨hzc, hx⟩ := (inl_target_iff B τ S c z).1 hz
    rw [ChartWeightFamily.chartWeight_apply _ hz, ChartWeightFamily.chartWeight_apply _ hzc]
    change extZ B τ (wk S P e₁ e₂ Pc k) ((differentialChart B τ S (Sum.inl c)).symm z) * _ =
      wk S P e₁ e₂ Pc k ((S.chart c).symm z) * _
    rw [inl_symm B τ S c hzc hx, extZ_apply]
    by_cases hw : wk S P e₁ e₂ Pc k ((S.chart c).symm z) = 0
    · rw [hw, zero_mul, zero_mul]
    · rw [ha c z ⟨hzc, tsupport_wk_metricExterior B S P e₁ e₂ he₁ he₂ Pc k
        (subset_tsupport _ hw)⟩]
  · rw [ChartWeightFamily.chartWeight_of_not_mem _ hz, zero_mul]
    by_cases hzc : z ∈ (S.chart c).target
    · rw [ChartWeightFamily.chartWeight_apply _ hzc]
      have hx : (S.chart c).symm z ∉ (B.exterior : Set X) := fun h =>
        hz ((inl_target_iff B τ S c z).2 ⟨hzc, h⟩)
      have hw : wk S P e₁ e₂ Pc k ((S.chart c).symm z) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h =>
          hx (tsupport_wk_exterior B S P e₁ e₂ he₁ he₂ Pc k h)
      change 0 = wk S P e₁ e₂ Pc k ((S.chart c).symm z) * _
      rw [hw, zero_mul]
    · rw [ChartWeightFamily.chartWeight_of_not_mem _ hzc, zero_mul]

/-! ### The neck term -/

/-- The second-end set `|τ| < |z| ≤ ρ₁` of the neck. -/
def endSet₂ (ρ₁ : ℝ) : Set ℂ := {z | ‖τ.value‖ < ‖z‖ ∧ ‖z‖ ≤ ρ₁}

/-- The cap-side set `|τ|/ρ₁ ≤ |w| < 1`. -/
def capSet₂ (ρ₁ : ℝ) : Set ℂ := {w | ‖τ.value‖ / ρ₁ ≤ ‖w‖ ∧ ‖w‖ < 1}

theorem endSet₂_measurable : MeasurableSet (endSet₂ τ ρ₁) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

theorem capSet₂_measurable : MeasurableSet (capSet₂ τ ρ₁) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

include h₁ in
theorem image_capSet₂ : (fun w => τ.value / w) '' capSet₂ τ ρ₁ = endSet₂ τ ρ₁ := by
  have ht := norm_pos_iff.mpr τ.nonzero
  have hρ : 0 < ρ₁ := by linarith
  ext z
  constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (div_pos ht hρ) hw1
    refine ⟨?_, ?_⟩
    · rw [norm_div, lt_div_iff₀ hw0]; nlinarith
    · rw [norm_div, div_le_iff₀ hw0]
      rw [div_le_iff₀ hρ] at hw1; linarith
  · rintro ⟨hz1, hz2⟩
    have hz0 : 0 < ‖z‖ := lt_of_le_of_lt (norm_nonneg _) hz1
    refine ⟨τ.value / z, ⟨?_, ?_⟩, ?_⟩
    · rw [norm_div, div_le_div_iff₀ hρ hz0]; nlinarith
    · rw [norm_div, div_lt_one hz0]; exact hz1
    · simp only
      field_simp [τ.nonzero, norm_pos_iff.mp hz0]

include h₁ h₁₂ h₂ in
theorem neck_split (hDf0 : ∀ i z, z ∉ (differentialChart B τ S i).target → Df i z = 0) (z : ℂ) :
    neckW B τ S P e₁ e₂ he₁ he₂ hcharts Pc z * Df (Sum.inr ()) z -
        (annRegion ρ₁ ρ₂).indicator (Df (Sum.inr ())) z =
      {z : ℂ | ρ₂ < ‖z‖}.indicator
          (fun z => neckW B τ S P e₁ e₂ he₁ he₂ hcharts Pc z * Df (Sum.inr ()) z) z +
        (endSet₂ τ ρ₁).indicator
          (fun z => neckW B τ S P e₁ e₂ he₁ he₂ hcharts Pc z * Df (Sum.inr ()) z) z := by
  have ht := norm_pos_iff.mpr τ.nonzero
  by_cases hn : z ∈ τ.neck
  · by_cases ha : z ∈ annRegion ρ₁ ρ₂
    · have h1 : z ∉ {z : ℂ | ρ₂ < ‖z‖} := fun h => by
        have : ‖z‖ ≤ ρ₂ := ha.2; simp only [mem_setOf_eq] at h; linarith
      have h2 : z ∉ endSet₂ τ ρ₁ := fun h => by
        have h3 : ρ₁ < ‖z‖ := ha.1
        have h4 : ‖z‖ ≤ ρ₁ := h.2
        linarith
      rw [indicator_of_mem ha, indicator_of_notMem h1, indicator_of_notMem h2,
        neckW_ann B τ S P e₁ e₂ he₁ he₂ hcharts Pc h₁ h₁₂ h₂ ha]
      ring
    · rw [indicator_of_notMem ha, sub_zero]
      by_cases h1 : ρ₂ < ‖z‖
      · have h2 : z ∉ endSet₂ τ ρ₁ := fun h => by linarith [h.2]
        rw [indicator_of_mem (show z ∈ {z : ℂ | ρ₂ < ‖z‖} from h1), indicator_of_notMem h2,
          add_zero]
      · have h2 : z ∈ endSet₂ τ ρ₁ := by
          refine ⟨hn.1, ?_⟩
          by_contra h
          exact ha ⟨lt_of_not_ge h, le_of_not_gt h1⟩
        rw [indicator_of_notMem (show z ∉ {z : ℂ | ρ₂ < ‖z‖} from h1), indicator_of_mem h2,
          zero_add]
  · have hD : Df (Sum.inr ()) z = 0 := hDf0 _ z (by rw [inr_target]; exact hn)
    have hann : z ∉ annRegion ρ₁ ρ₂ := fun h => by
      have h3 : ρ₁ < ‖z‖ := h.1
      have h4 : ‖z‖ ≤ ρ₂ := h.2
      exact hn ⟨by linarith, by linarith⟩
    rw [indicator_of_notMem hann, hD, mul_zero, sub_zero]
    have e1 : {z : ℂ | ρ₂ < ‖z‖}.indicator
        (fun z => neckW B τ S P e₁ e₂ he₁ he₂ hcharts Pc z * Df (Sum.inr ()) z) z = 0 := by
      by_cases h : z ∈ {z : ℂ | ρ₂ < ‖z‖}
      · rw [indicator_of_mem h, hD, mul_zero]
      · rw [indicator_of_notMem h]
    have e2 : (endSet₂ τ ρ₁).indicator
        (fun z => neckW B τ S P e₁ e₂ he₁ he₂ hcharts Pc z * Df (Sum.inr ()) z) z = 0 := by
      by_cases h : z ∈ endSet₂ τ ρ₁
      · rw [indicator_of_mem h, hD, mul_zero]
      · rw [indicator_of_notMem h]
    rw [e1, e2, add_zero]

include h₁ h₁₂ h₂ hDc in
theorem neck_first_term (hb : ∀ u : ℂ, ρ₂ ≤ ‖u‖ → ‖u‖ < 1 → Df (Sum.inr ()) u = Dc e₁ u) :
    ∫ z, {z : ℂ | ρ₂ < ‖z‖}.indicator
        (fun z => neckW B τ S P e₁ e₂ he₁ he₂ hcharts Pc z * Df (Sum.inr ()) z) z =
      (∫ z, capBump z * Dc e₁ z) - ∫ z, (ball (0 : ℂ) ρ₂).indicator (Dc e₁) z := by
  have hset : {z : ℂ | ρ₂ < ‖z‖} = (closedBall (0 : ℂ) ρ₂)ᶜ := by
    ext z; simp [not_le]
  have hpt : {z : ℂ | ρ₂ < ‖z‖}.indicator
      (fun z => neckW B τ S P e₁ e₂ he₁ he₂ hcharts Pc z * Df (Sum.inr ()) z) =
      (closedBall (0 : ℂ) ρ₂)ᶜ.indicator (fun z => capBump z * Dc e₁ z) := by
    rw [← hset]
    funext z
    by_cases h : z ∈ {z : ℂ | ρ₂ < ‖z‖}
    · rw [indicator_of_mem h, indicator_of_mem h,
        neckW_first B τ S P e₁ e₂ he₁ he₂ hcharts Pc h₁ h₁₂ h₂ h]
      by_cases h1 : ‖z‖ < 1
      · rw [hb z (le_of_lt h) h1]
      · rw [capBump_zero (by linarith [le_of_not_gt h1]), zero_mul, zero_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  have hint := bump_first_integrable B S P e₁ he₁ Dc hDc
  have hρ : ∀ z ∈ ball (0 : ℂ) ρ₂, capBump z = 1 := fun z hz => capBump_one (by
    have : ‖z‖ < ρ₂ := by simpa using hz
    linarith)
  rw [hpt, ← integral_compl_ball hint hρ, integral_indicator measurableSet_closedBall.compl,
    integral_indicator measurableSet_ball.compl]
  -- the circle `|z| = ρ₂` is null
  have h1 := integral_add_compl (μ := (volume : Measure ℂ)) (measurableSet_closedBall
    (x := (0 : ℂ)) (ε := ρ₂)) hint
  have h2 := integral_add_compl (μ := (volume : Measure ℂ)) (measurableSet_ball
    (x := (0 : ℂ)) (ε := ρ₂)) hint
  have h3 := integral_closedBall_eq_ball (fun z => capBump z * Dc e₁ z) ρ₂
  rw [integral_indicator measurableSet_closedBall, integral_indicator measurableSet_ball] at h3
  linarith

include h₁ h₁₂ h₂ hDc in
theorem neck_second_term
    (hc : ∀ w : ℂ, ‖τ.value‖ / ρ₁ ≤ ‖w‖ → ‖w‖ < 1 →
      Dc e₂ w = swapJacobian τ w * Df (Sum.inr ()) (τ.value / w)) :
    ∫ z, (endSet₂ τ ρ₁).indicator
        (fun z => neckW B τ S P e₁ e₂ he₁ he₂ hcharts Pc z * Df (Sum.inr ()) z) z =
      (∫ z, capBump z * Dc e₂ z) - ∫ z, (ball (0 : ℂ) (‖τ.value‖ / ρ₁)).indicator (Dc e₂) z := by
  have ht := norm_pos_iff.mpr τ.nonzero
  have hρ : 0 < ρ₁ := by linarith
  obtain ⟨s1, s2, s3, s4⟩ := second_radii τ h₁ h₁₂ h₂
  rw [integral_indicator (endSet₂_measurable τ), ← image_capSet₂ τ h₁,
    integral_image_inv τ.value τ.nonzero (capSet₂_measurable τ) (fun w hw => norm_pos_iff.mp
      (lt_of_lt_of_le (div_pos ht hρ) hw.1))]
  have hpt : ∀ w ∈ capSet₂ τ ρ₁, Complex.normSq (τ.value / w ^ 2) *
      (neckW B τ S P e₁ e₂ he₁ he₂ hcharts Pc (τ.value / w) * Df (Sum.inr ()) (τ.value / w)) =
      capBump w * Dc e₂ w := by
    intro w hw
    have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (div_pos ht hρ) hw.1)
    have hmem : τ.value / w ∈ endSet₂ τ ρ₁ := by
      rw [← image_capSet₂ τ h₁]; exact ⟨w, hw, rfl⟩
    have hn : τ.value / w ∈ τ.neck := div_mem_neck (by linarith [hw.1]) hw.2
    rw [neckW_second B τ S P e₁ e₂ he₁ he₂ hcharts Pc h₁ h₁₂ h₂ hn hmem.2,
      div_div_cancel₀ τ.nonzero, hc w hw.1 hw.2, Complex.normSq_eq_norm_sq, swapJacobian]
    ring
  rw [setIntegral_congr_fun (capSet₂_measurable τ) hpt]
  have hint := bump_second_integrable B S P e₂ he₂ Dc hDc
  have hball : ∀ z ∈ ball (0 : ℂ) (‖τ.value‖ / ρ₁), capBump z = 1 := fun z hz => capBump_one (by
    have : ‖z‖ < ‖τ.value‖ / ρ₁ := by simpa using hz
    linarith)
  rw [← integral_compl_ball hint hball, ← integral_indicator (capSet₂_measurable τ)]
  congr 1; funext w
  by_cases h1 : ‖w‖ < 1
  · by_cases h2 : ‖τ.value‖ / ρ₁ ≤ ‖w‖
    · have hm : w ∈ capSet₂ τ ρ₁ := ⟨h2, h1⟩
      have hm' : w ∈ (ball (0 : ℂ) (‖τ.value‖ / ρ₁))ᶜ := by simpa using h2
      rw [indicator_of_mem hm, indicator_of_mem hm']
    · have hm : w ∉ capSet₂ τ ρ₁ := fun h => h2 h.1
      have hm' : w ∉ (ball (0 : ℂ) (‖τ.value‖ / ρ₁))ᶜ := by simpa using lt_of_not_ge h2
      rw [indicator_of_notMem hm, indicator_of_notMem hm']
  · have hm : w ∉ capSet₂ τ ρ₁ := fun h => h1 h.2
    rw [indicator_of_notMem hm]
    by_cases hm' : w ∈ (ball (0 : ℂ) (‖τ.value‖ / ρ₁))ᶜ
    · rw [indicator_of_mem hm', capBump_zero (by linarith [le_of_not_gt h1]), zero_mul]
    · rw [indicator_of_notMem hm']

/-! ### The identity -/

include h₁ h₁₂ h₂ hDc hDf in
theorem outside_identity
    (hDc0 : ∀ c z, z ∉ (S.chart c).target → Dc c z = 0)
    (hDf0 : ∀ i z, z ∉ (differentialChart B τ S i).target → Df i z = 0)
    (ha : ∀ c z, z ∈ metricExteriorCoords B S c → Df (Sum.inl c) z = Dc c z)
    (hb : ∀ u : ℂ, ρ₂ ≤ ‖u‖ → ‖u‖ < 1 → Df (Sum.inr ()) u = Dc e₁ u)
    (hc : ∀ w : ℂ, ‖τ.value‖ / ρ₁ ≤ ‖w‖ → ‖w‖ < 1 →
      Dc e₂ w = swapJacobian τ w * Df (Sum.inr ()) (τ.value / w)) :
    (ChartWeightFamily.ofPartition _ Pc).familyIntegral Dc -
        ((∫ z, (ball (0 : ℂ) ρ₂).indicator (Dc e₁) z) +
          ∫ z, (ball (0 : ℂ) (‖τ.value‖ / ρ₁)).indicator (Dc e₂) z) =
      (ChartWeightFamily.ofPartition _ Pt).familyIntegral Df -
        ∫ z, (annRegion ρ₁ ρ₂).indicator (Df (Sum.inr ())) z := by
  rw [(ChartWeightFamily.ofPartition _ Pc).familyIntegral_eq
      (baseFam B S P e₁ e₂ he₁ he₂ Pc) hDc,
    (ChartWeightFamily.ofPartition _ Pt).familyIntegral_eq
      (fibFam B τ S P e₁ e₂ he₁ he₂ hcharts Pc) hDf]
  unfold ChartWeightFamily.familyIntegral
  change (∑ k : Pc.frames ⊕ Bool, ∫ z, (baseFam B S P e₁ e₂ he₁ he₂ Pc).chartWeight k z *
        Dc ((baseFam B S P e₁ e₂ he₁ he₂ Pc).chart k) z) - _ =
    (∑ k : Pc.frames ⊕ Unit, ∫ z, (fibFam B τ S P e₁ e₂ he₁ he₂ hcharts Pc).chartWeight k z *
        Df ((fibFam B τ S P e₁ e₂ he₁ he₂ hcharts Pc).chart k) z) - _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  change (∑ k : Pc.frames, ∫ z, (baseFam B S P e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inl k) z *
        Dc k.val z) +
      ((∫ z, (baseFam B S P e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inr true) z * Dc e₂ z) +
        ∫ z, (baseFam B S P e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inr false) z * Dc e₁ z) - _ =
    (∑ k : Pc.frames, ∫ z, (fibFam B τ S P e₁ e₂ he₁ he₂ hcharts Pc).chartWeight (Sum.inl k) z *
        Df (Sum.inl k.val) z) +
      (∑ u : Unit, ∫ z, (fibFam B τ S P e₁ e₂ he₁ he₂ hcharts Pc).chartWeight (Sum.inr u) z *
        Df (Sum.inr ()) z) - _
  simp only [Fintype.univ_unit, Finset.sum_singleton]
  rw [Finset.sum_congr rfl fun k _ => exterior_term B τ S P e₁ e₂ he₁ he₂ hcharts Pc Dc Df hDc0 ha k]
  simp only [baseFam_chartWeight_first, baseFam_chartWeight_second]
  have hN := neckW_integrable B τ S P e₁ e₂ he₁ he₂ hcharts Pc Df hDf
  have hann : (annRegion ρ₁ ρ₂).indicator (Df (Sum.inr ())) =
      (annRegion ρ₁ ρ₂).indicator
        (fun z => neckW B τ S P e₁ e₂ he₁ he₂ hcharts Pc z * Df (Sum.inr ()) z) := by
    funext z
    by_cases h : z ∈ annRegion ρ₁ ρ₂
    · rw [indicator_of_mem h, indicator_of_mem h,
        neckW_ann B τ S P e₁ e₂ he₁ he₂ hcharts Pc h₁ h₁₂ h₂ h, one_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  have hmeasAnn : MeasurableSet (annRegion ρ₁ ρ₂) :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hU₁ : MeasurableSet {z : ℂ | ρ₂ < ‖z‖} := measurableSet_lt measurable_const measurable_norm
  have hsplit := integral_congr_ae (μ := (volume : Measure ℂ))
    (Eventually.of_forall (neck_split B τ S P e₁ e₂ he₁ he₂ hcharts Pc h₁ h₁₂ h₂ Df hDf0))
  rw [integral_sub hN (by rw [hann]; exact hN.indicator hmeasAnn),
    integral_add (hN.indicator hU₁) (hN.indicator (endSet₂_measurable τ)),
    neck_first_term B τ S P e₁ e₂ he₁ he₂ hcharts Pc h₁ h₁₂ h₂ Dc Df hDc hb,
    neck_second_term B τ S P e₁ e₂ he₁ he₂ hcharts Pc h₁ h₁₂ h₂ Dc Df hDc hc] at hsplit
  change (∫ z, neckW B τ S P e₁ e₂ he₁ he₂ hcharts Pc z * Df (Sum.inr ()) z) -
    ∫ z, (annRegion ρ₁ ρ₂).indicator (Df (Sum.inr ())) z = _ at hsplit
  linarith

end Energy

end ArithCoh.Jorgenson.Gluing.ExteriorTransfer
