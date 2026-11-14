module

public import RequestProject.Jorgenson.Gluing.ExteriorTransferTrace
public import RequestProject.Jorgenson.Surface.ZetaZeroGenusSpinShift
public import RequestProject.Archimedean.ChartFrameDbarCovariance

/-!
# The exterior transfer, part 9: pointwise agreement of the energy densities (T5/T6)

For a smooth fibre section `f` and its transfer `g = transferSec … f` (concrete cutoffs):

* **exterior** (`dbarDensity_ext`, `scalarDensity_ext`): on the metric exterior (outside the two
  half disks) of every base chart `c`, the densities of `g` in `c` and of `f` in `inl c` agree —
  both metrics are the background `A` there (`flatFibreMetric_inl_weight`,
  `matchedCapped_weight_ext`) and `g = f` near the point;
* **first end** (`dbarDensity_first`, `scalarDensity_first`): for `ρ₂ ≤ |u| < 1` the densities
  of `g` in `e₁` and of `f` in the neck chart agree (`GateMatchedFibre`);
* **second end** (`dbarDensity_second`, `scalarDensity_second`): for `|τ|/ρ₁ ≤ |w| < 1`,
  `D_g,e₂(w) = |τ/w²|² · D_f,neck(τ/w)` (the plumbing change of variables, with the spin frame
  `√(-τ)/w`).
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold Real
open Set Filter
open ArithCoh.Archimedean (localDbar localDbar_mul_comp_of_hasDerivAt)
open ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Gluing.ExteriorIso ArithCoh.Jorgenson.Gluing.NeckTrace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorTransfer

/-! ### Generic: the ∂̄ coefficient is the local Wirtinger derivative of the coefficient -/

section Generic

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

theorem localDbar_congr_ev {F G : ℂ → ℂ} {z : ℂ} (h : F =ᶠ[𝓝 z] G) :
    localDbar F z = localDbar G z := by
  unfold localDbar; rw [h.fderiv_eq]

theorem dbarCoeff_eq_localDbar (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreOriginalLineDbarCoefficient 𝔛 f i z =
      localDbar (complexFibreOriginalLineCoefficient 𝔛 f i) z := by
  rw [complexFibreOriginalLineDbarCoefficient_eq_representative 𝔛 f i hz]
  apply localDbar_congr_ev
  filter_upwards [(complexFibreLineFrameChart 𝔛 i).open_target.mem_nhds hz] with w hw
  exact (complexFibreOriginalLineCoefficient_eq_representative 𝔛 f i hw).symm

variable {𝔐' : Type} [TopologicalSpace 𝔐'] [CompactSpace 𝔐'] [T2Space 𝔐'] {𝔜 : LineAtlas 𝔐'}

/-- Equal coefficients near a point give equal ∂̄ coefficients. -/
theorem dbarCoeff_eq_of_ev (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (g : complexFibreOpenSmoothLineZeroSubmodule 𝔜 ⊤) (i : 𝔛.ι) (j : 𝔜.ι) {z : ℂ}
    (hi : z ∈ (complexFibreLineFrameChart 𝔛 i).target)
    (hj : z ∈ (complexFibreLineFrameChart 𝔜 j).target)
    (h : complexFibreOriginalLineCoefficient 𝔛 f i =ᶠ[𝓝 z]
      complexFibreOriginalLineCoefficient 𝔜 g j) :
    complexFibreOriginalLineDbarCoefficient 𝔛 f i z =
      complexFibreOriginalLineDbarCoefficient 𝔜 g j z := by
  rw [dbarCoeff_eq_localDbar f i hi, dbarCoeff_eq_localDbar g j hj]
  exact localDbar_congr_ev h

end Generic

section Density

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) {τ : Parameter} (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X))) (L : ℝ)

/-! ### The metrics on the metric exterior -/

theorem metricExterior_first_norm {x : X} (hx : x ∈ (B.metricExterior : Set X))
    (hf : x ∈ B.first.source) : (1 / 2 : ℝ) < ‖B.first x‖ := by
  by_contra h
  apply hx
  left
  refine ⟨B.first x, ?_, B.first.left_inv hf⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using le_of_not_gt h

theorem metricExterior_second_norm {x : X} (hx : x ∈ (B.metricExterior : Set X))
    (hf : x ∈ B.second.source) : (1 / 2 : ℝ) < ‖B.second x‖ := by
  by_contra h
  apply hx
  right
  refine ⟨B.second x, ?_, B.second.left_inv hf⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using le_of_not_gt h

/-- The flattening weight vanishes on the exterior charts at metric-exterior points. -/
theorem flatNeckWeight_inl_zero (c : S.ι) {z : ℂ} (hz : z ∈ metricExteriorCoords B S c) :
    (flatNeckWeight B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A).chart
      (Sum.inl c) z = 0 := by
  have hext : (S.chart c).symm z ∈ (B.exterior : Set X) := metricExterior_subset B hz.2
  have ht : z ∈ (differentialChart B τ S (Sum.inl c)).target :=
    (inl_target_iff B τ S c z).2 ⟨hz.1, hext⟩
  rw [ComplexFibreSmoothWeight.chart_of_mem _ _ ht]
  change chartExtend (PaperJ.surfaceScalarAtlas (plumbingDifferentialAtlas B τ S
      hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂))) (Sum.inr ()) (fibreFlatChartFn B τ (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A)
    ((differentialChart B τ S (Sum.inl c)).symm z) = 0
  rw [inl_symm B τ S c hz.1 hext]
  by_cases hs : exteriorInclusion B τ ⟨_, hext⟩ ∈
      (complexFibreLineFrameChart (PaperJ.surfaceScalarAtlas (plumbingDifferentialAtlas B τ S
        hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂))) (Sum.inr ())).source
  · rw [chartExtend_of_mem _ _ hs]
    obtain ⟨z', -, hz'⟩ := hs
    change fibreFlatChartFn B τ _ _ A (differentialChart B τ S (Sum.inr ())
      (exteriorInclusion B τ ⟨_, hext⟩)) = 0
    rw [← hz', inr_apply]
    apply flatNeckLogRatio_eq_zero_of_not_mem
    have hb := (neck_eq_ext_iff B τ z' ⟨_, hext⟩).1 hz'.symm
    have hm := hz.2
    intro hann
    rcases hb with hb | hb
    · have hzt : (z' : ℂ) ∈ B.first.target :=
        B.first_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using z'.2.2.le)
      have hsrc : (S.chart c).symm z ∈ B.first.source := by
        rw [show (S.chart c).symm z = B.first.symm z' from hb]; exact B.first.map_target hzt
      have h1 := metricExterior_first_norm B hm hsrc
      rw [show (S.chart c).symm z = B.first.symm z' from hb, B.first.right_inv hzt] at h1
      linarith [hann.2]
    · have hw1 := inverse_coordinate_lt_one τ z'
      have hzt : τ.value / (z' : ℂ) ∈ B.second.target :=
        B.second_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using hw1.le)
      have hsrc : (S.chart c).symm z ∈ B.second.source := by
        rw [show (S.chart c).symm z = B.second.symm (τ.value / z') from hb]
        exact B.second.map_target hzt
      have h1 := metricExterior_second_norm B hm hsrc
      rw [show (S.chart c).symm z = B.second.symm (τ.value / z') from hb,
        B.second.right_inv hzt] at h1
      have hz0 : (z' : ℂ) ≠ 0 := Plumbing.neck_ne_zero τ z'
      have hzn : 0 < ‖(z' : ℂ)‖ := norm_pos_iff.mpr hz0
      rw [norm_div] at h1
      have ht := norm_pos_iff.mpr τ.nonzero
      have : ‖(z' : ℂ)‖ < 2 * ‖τ.value‖ := by
        rw [lt_div_iff₀ hzn] at h1; linarith
      linarith [hann.1]
  · exact chartExtend_of_not_mem _ _ hs

theorem flatFibreMetric_inl_weight (c : S.ι) {z : ℂ} (hz : z ∈ metricExteriorCoords B S c) :
    (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂).weight (Sum.inl c) z =
      A.weight ⟨S.chart c, hcharts c⟩ z := by
  rw [PaperJ.conformalAtlasMetric_weight, flatNeckWeight_inl_zero B S e₁ e₂ he₁ he₂ hcharts A c hz,
    mul_zero, Real.exp_zero, one_mul]
  exact ZetaZeroGenus.plumbingSpinAtlasMetric_exterior_weight B τ S hcharts A _ _ c hz

theorem matchedCapped_weight_ext (c : S.ι) {z : ℂ} (hz : z ∈ metricExteriorCoords B S c) :
    (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight c z =
      A.weight ⟨S.chart c, hcharts c⟩ z := by
  rw [Gluing.matchedCappedBaseMetric_weight]
  have h0 : (matchedCappedBaseWeight B S hcharts A e₁ e₂ he₁ he₂ L).chart c z = 0 := by
    rw [ComplexFibreSmoothWeight.chart_of_mem _ _ hz.1]
    change chartExtend (PaperJ.surfaceScalarAtlas S) e₁ _ ((S.chart c).symm z) +
      chartExtend (PaperJ.surfaceScalarAtlas S) e₂ _ ((S.chart c).symm z) = 0
    have hm := hz.2
    have k1 : chartExtend (PaperJ.surfaceScalarAtlas S) e₁
        (matchedCapChartFn (A.weight ⟨S.chart e₁, hcharts e₁⟩) (capRadius L))
        ((S.chart c).symm z) = 0 := by
      by_cases hs : (S.chart c).symm z ∈ (S.chart e₁).source
      · rw [chartExtend_of_mem _ _ hs]
        apply matchedCapChartFn_eq_zero_of_half_le
        have := metricExterior_first_norm B hm (he₁ ▸ hs)
        change (1 / 2 : ℝ) ≤ ‖S.chart e₁ ((S.chart c).symm z)‖
        rw [he₁]; exact this.le
      · exact chartExtend_of_not_mem _ _ hs
    have k2 : chartExtend (PaperJ.surfaceScalarAtlas S) e₂
        (matchedCapChartFn (A.weight ⟨S.chart e₂, hcharts e₂⟩) (capRadius L))
        ((S.chart c).symm z) = 0 := by
      by_cases hs : (S.chart c).symm z ∈ (S.chart e₂).source
      · rw [chartExtend_of_mem _ _ hs]
        apply matchedCapChartFn_eq_zero_of_half_le
        have := metricExterior_second_norm B hm (he₂ ▸ hs)
        change (1 / 2 : ℝ) ≤ ‖S.chart e₂ ((S.chart c).symm z)‖
        rw [he₂]; exact this.le
      · exact chartExtend_of_not_mem _ _ hs
    rw [k1, k2, add_zero]
  rw [h0, Real.exp_zero, one_mul]

/-! ### The densities on the metric exterior -/

variable {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
  (f : complexFibreOpenSmoothLineZeroSubmodule (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
  (K₁ K₂ : TransferCutoff τ)

theorem coeff_ev_ext (c : S.ι) {z : ℂ} (hz : z ∈ (differentialChart B τ S (Sum.inl c)).target) :
    complexFibreOriginalLineCoefficient (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) f
        (Sum.inl c) =ᶠ[𝓝 z]
      complexFibreOriginalLineCoefficient (spinLineAtlas P)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts K₁ K₂ f) c := by
  filter_upwards [(differentialChart B τ S (Sum.inl c)).open_target.mem_nhds hz] with w hw
  have hw' := (inl_target_iff B τ S c w).1 hw
  rw [coeff_transferSec B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c hw'.1,
    transferFam_ext B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c hw'.2]

theorem dbarDensity_ext (c : S.ι) {z : ℂ} (hz : z ∈ metricExteriorCoords B S c) :
    complexFibreLineDbarEnergyDensity (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f (Sum.inl c) z =
      complexFibreLineDbarEnergyDensity (spinLineAtlas P)
        (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts K₁ K₂ f) c z := by
  have ht : z ∈ (differentialChart B τ S (Sum.inl c)).target :=
    (inl_target_iff B τ S c z).2 ⟨hz.1, metricExterior_subset B hz.2⟩
  unfold complexFibreLineDbarEnergyDensity
  rw [dbarCoeff_eq_of_ev (𝔛 := plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    (𝔜 := spinLineAtlas P) f _ (Sum.inl c) c ht hz.1
    (coeff_ev_ext B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c ht)]
  congr 1
  change spinFrameMetric (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂) (Sum.inl c) z =
    spinFrameMetric (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L) c z
  rw [spinFrameMetric, spinFrameMetric, flatFibreMetric_inl_weight B S e₁ e₂ he₁ he₂ hcharts A c hz,
    matchedCapped_weight_ext B S e₁ e₂ he₁ he₂ hcharts A L c hz]

theorem scalarDensity_ext (c : S.ι) {z : ℂ} (hz : z ∈ metricExteriorCoords B S c) :
    complexFibreLineScalarEnergyDensity (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f (Sum.inl c) z =
      complexFibreLineScalarEnergyDensity (spinLineAtlas P)
        (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
        (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts K₁ K₂ f) c z := by
  have ht : z ∈ (differentialChart B τ S (Sum.inl c)).target :=
    (inl_target_iff B τ S c z).2 ⟨hz.1, metricExterior_subset B hz.2⟩
  unfold complexFibreLineScalarEnergyDensity
  rw [(coeff_ev_ext B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ c ht).eq_of_nhds]
  change (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂).weight (Sum.inl c) z *
      (spinFrameMetric (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂) (Sum.inl c) z * _) =
    (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight c z *
      (spinFrameMetric (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L) c z * _)
  rw [spinFrameMetric, spinFrameMetric, flatFibreMetric_inl_weight B S e₁ e₂ he₁ he₂ hcharts A c hz,
    matchedCapped_weight_ext B S e₁ e₂ he₁ he₂ hcharts A L c hz]

/-! ### The first end -/

theorem coeff_ev_first {u : ℂ} (hu : ρ₂ ≤ ‖u‖) (hu1 : ‖u‖ < 1) :
    complexFibreOriginalLineCoefficient (spinLineAtlas P)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts (firstCut τ h₁ h₁₂ h₂) K₂ f) e₁ =ᶠ[𝓝 u]
      neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f := by
  obtain ⟨m1, m2, m3, hρ₁⟩ := mid_props τ h₁ h₁₂ h₂
  have hopen : IsOpen {v : ℂ | (ρ₁ + ρ₂) / 2 < ‖v‖ ∧ ‖v‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  filter_upwards [hopen.mem_nhds (show u ∈ {v : ℂ | (ρ₁ + ρ₂) / 2 < ‖v‖ ∧ ‖v‖ < 1} from
    ⟨by linarith, hu1⟩)] with v hv
  exact coeff_transferSec_first B S P e₁ e₂ he₁ he₂ hcharts f _ K₂ hv.2
    (firstCut_one τ h₁ h₁₂ h₂ hv.1.le)

include h₁ h₁₂ in
theorem neck_of_first {u : ℂ} (hu : ρ₂ ≤ ‖u‖) (hu1 : ‖u‖ < 1) : u ∈ τ.neck := by
  have := tau_lt_rho₁ τ h₁
  exact ⟨by linarith, hu1⟩

include h₁ h₁₂ in
theorem first_metric_eq (k₁ : Real.sqrt 2 * capRadius L < ρ₂) {u : ℂ} (hu : ρ₂ ≤ ‖u‖)
    (hu1 : ‖u‖ < 1) :
    (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂).weight (Sum.inr ()) u =
      (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₁ u := by
  apply Gluing.flatFibreMetric_neck_weight_eq_matchedCappedBaseMetric_first B τ S hcharts A
    e₁ e₂ he₁ he₂ L (by linarith) _ hu1
  have hδ := capRadius_pos L
  have h2 : Real.sqrt 2 * capRadius L < ‖u‖ := k₁.trans_le hu
  have hs : (Real.sqrt 2 * capRadius L) ^ 2 = 2 * capRadius L ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [mul_pos (Real.sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num)) hδ]

theorem dbarDensity_first (k₁ : Real.sqrt 2 * capRadius L < ρ₂) {u : ℂ} (hu : ρ₂ ≤ ‖u‖)
    (hu1 : ‖u‖ < 1) :
    complexFibreLineDbarEnergyDensity (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f (Sum.inr ()) u =
      complexFibreLineDbarEnergyDensity (spinLineAtlas P)
        (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts (firstCut τ h₁ h₁₂ h₂) K₂ f) e₁ u := by
  have hn : u ∈ (differentialChart B τ S (Sum.inr ())).target := by
    rw [inr_target]; exact neck_of_first h₁ h₁₂ hu hu1
  unfold complexFibreLineDbarEnergyDensity
  rw [dbarCoeff_eq_of_ev (𝔛 := plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    (𝔜 := spinLineAtlas P) f _ (Sum.inr ()) e₁ hn (first_target B S e₁ he₁ hu1)
    (coeff_ev_first B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ f K₂ hu hu1).symm]
  congr 1
  change spinFrameMetric (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂) (Sum.inr ()) u =
    spinFrameMetric (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L) e₁ u
  rw [spinFrameMetric, spinFrameMetric,
    first_metric_eq B S e₁ e₂ he₁ he₂ hcharts A L h₁ h₁₂ k₁ hu hu1]

theorem scalarDensity_first (k₁ : Real.sqrt 2 * capRadius L < ρ₂) {u : ℂ} (hu : ρ₂ ≤ ‖u‖)
    (hu1 : ‖u‖ < 1) :
    complexFibreLineScalarEnergyDensity (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f (Sum.inr ()) u =
      complexFibreLineScalarEnergyDensity (spinLineAtlas P)
        (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
        (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts (firstCut τ h₁ h₁₂ h₂) K₂ f) e₁ u := by
  unfold complexFibreLineScalarEnergyDensity
  rw [(coeff_ev_first B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ f K₂ hu hu1).eq_of_nhds]
  change (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂).weight (Sum.inr ()) u *
      (spinFrameMetric (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂) (Sum.inr ()) u * _) =
    (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₁ u *
      (spinFrameMetric (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L) e₁ u * _)
  rw [spinFrameMetric, spinFrameMetric,
    first_metric_eq B S e₁ e₂ he₁ he₂ hcharts A L h₁ h₁₂ k₁ hu hu1]

/-! ### The second end -/

theorem coeff_ev_second {w : ℂ} (hw : ‖τ.value‖ / ρ₁ ≤ ‖w‖) (hw1 : ‖w‖ < 1) :
    complexFibreOriginalLineCoefficient (spinLineAtlas P)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts K₁ (secondCut τ h₁ h₁₂ h₂) f) e₂ =ᶠ[𝓝 w]
      fun v => neckSpinRoot τ / v * neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f (τ.value / v) := by
  obtain ⟨s1, s2, s3, s4⟩ := second_radii τ h₁ h₁₂ h₂
  have hopen : IsOpen {v : ℂ | ‖τ.value‖ / ((ρ₁ + ρ₂) / 2) < ‖v‖ ∧ ‖v‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  filter_upwards [hopen.mem_nhds (show w ∈ {v : ℂ | ‖τ.value‖ / ((ρ₁ + ρ₂) / 2) < ‖v‖ ∧
    ‖v‖ < 1} from ⟨by linarith, hw1⟩)] with v hv
  exact coeff_transferSec_second B S P e₁ e₂ he₁ he₂ hcharts f K₁ _ hv.2
    (secondCut_one τ h₁ h₁₂ h₂ hv.1.le)

include h₁ h₁₂ h₂ in
theorem second_metric_eq (k₂ : Real.sqrt 2 * capRadius L < ‖τ.value‖ / ρ₁) {w : ℂ}
    (hw : ‖τ.value‖ / ρ₁ ≤ ‖w‖) (hw1 : ‖w‖ < 1) :
    (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂).weight (Sum.inr ()) (τ.value / w) *
        swapJacobian τ w =
      (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₂ w := by
  obtain ⟨s1, s2, s3, s4⟩ := second_radii τ h₁ h₁₂ h₂
  have hρ₁ := (mid_props τ h₁ h₁₂ h₂).2.2.2
  have ht := norm_pos_iff.mpr τ.nonzero
  apply Gluing.flatFibreMetric_neck_swap_weight_eq_matchedCappedBaseMetric_second B τ S hcharts A
    e₁ e₂ he₁ he₂ L _ _ hw1
  · have : 4 * ‖τ.value‖ < ‖τ.value‖ / ρ₁ := by
      rw [lt_div_iff₀ hρ₁]; nlinarith
    linarith
  · have hδ := capRadius_pos L
    have h2 : Real.sqrt 2 * capRadius L < ‖w‖ := k₂.trans_le hw
    have hs : (Real.sqrt 2 * capRadius L) ^ 2 = 2 * capRadius L ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [mul_pos (Real.sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num)) hδ]

include h₁ h₁₂ h₂ in
theorem second_facts {w : ℂ} (hw : ‖τ.value‖ / ρ₁ ≤ ‖w‖) (hw1 : ‖w‖ < 1) :
    w ≠ 0 ∧ τ.value / w ∈ τ.neck ∧ ‖τ.value‖ < ‖w‖ := by
  obtain ⟨s1, s2, s3, s4⟩ := second_radii τ h₁ h₁₂ h₂
  have ht := norm_pos_iff.mpr τ.nonzero
  have hlt : ‖τ.value‖ < ‖w‖ := by
    have : ‖τ.value‖ < ‖τ.value‖ / ρ₁ := by linarith
    linarith
  exact ⟨norm_pos_iff.mp (ht.trans hlt), div_mem_neck hlt hw1, hlt⟩

theorem swapJacobian_eq_sq {w : ℂ} (hw : w ≠ 0) :
    swapJacobian τ w = (‖τ.value‖ / ‖w‖ ^ 2) ^ 2 := by
  rw [swapJacobian, norm_div, norm_pow]

theorem normSq_root_div {w : ℂ} (hw : w ≠ 0) :
    Complex.normSq (neckSpinRoot τ / w) = ‖τ.value‖ / ‖w‖ ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, norm_div, norm_neckSpinRoot, div_pow,
    Real.sq_sqrt (norm_nonneg _)]

include h₁ h₁₂ h₂ in
theorem localDbar_second {w : ℂ} (hw : ‖τ.value‖ / ρ₁ ≤ ‖w‖) (hw1 : ‖w‖ < 1) :
    localDbar (fun v => neckSpinRoot τ / v * neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f
        (τ.value / v)) w =
      neckSpinRoot τ / w * localDbar (neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f) (τ.value / w) *
        star (-(τ.value / w ^ 2)) := by
  obtain ⟨hw0, hn, -⟩ := second_facts h₁ h₁₂ h₂ hw hw1
  have hT : HasDerivAt (fun v : ℂ => τ.value / v) (-(τ.value / w ^ 2)) w := by
    have := (hasDerivAt_inv hw0).const_mul τ.value
    simpa [div_eq_mul_inv, mul_neg] using this
  have hg : HasDerivAt (fun v : ℂ => neckSpinRoot τ / v) (-(neckSpinRoot τ / w ^ 2)) w := by
    have := (hasDerivAt_inv hw0).const_mul (neckSpinRoot τ)
    simpa [div_eq_mul_inv, mul_neg] using this
  have hF : DifferentiableAt ℝ (neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f) (τ.value / w) :=
    ((neckCoeff_contDiffOn B S P e₁ e₂ he₁ he₂ hcharts f).contDiffAt
      (τ.neck.isOpen.mem_nhds hn)).differentiableAt (by simp)
  exact localDbar_mul_comp_of_hasDerivAt hF hT hg

theorem dbarCoeff_second {w : ℂ} (hw : ‖τ.value‖ / ρ₁ ≤ ‖w‖) (hw1 : ‖w‖ < 1) :
    Complex.normSq (complexFibreOriginalLineDbarCoefficient (spinLineAtlas P)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts K₁ (secondCut τ h₁ h₁₂ h₂) f) e₂ w) =
      ‖τ.value‖ / ‖w‖ ^ 2 * swapJacobian τ w *
        Complex.normSq (complexFibreOriginalLineDbarCoefficient
          (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) f (Sum.inr ()) (τ.value / w)) := by
  obtain ⟨hw0, hn, -⟩ := second_facts h₁ h₁₂ h₂ hw hw1
  have hnt : τ.value / w ∈ (complexFibreLineFrameChart
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ())).target := by
    change _ ∈ (differentialChart B τ S (Sum.inr ())).target
    rw [inr_target]; exact hn
  rw [dbarCoeff_eq_localDbar (𝔛 := spinLineAtlas P)
    (transferSec B S P e₁ e₂ he₁ he₂ hcharts K₁ (secondCut τ h₁ h₁₂ h₂) f) e₂
    (second_target B S e₂ he₂ hw1),
    localDbar_congr_ev (coeff_ev_second B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ f K₁ hw hw1),
    localDbar_second B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ f hw hw1,
    dbarCoeff_eq_localDbar f (Sum.inr ()) hnt]
  rw [Complex.normSq_mul, Complex.normSq_mul, normSq_root_div hw0, show star (-(τ.value / w ^ 2)) = (starRingEnd ℂ) (-(τ.value / w ^ 2)) from rfl,
    Complex.normSq_conj, Complex.normSq_neg, Complex.normSq_eq_norm_sq (τ.value / w ^ 2), swapJacobian]
  ring

theorem coeff_second {w : ℂ} (hw : ‖τ.value‖ / ρ₁ ≤ ‖w‖) (hw1 : ‖w‖ < 1) :
    Complex.normSq (complexFibreOriginalLineCoefficient (spinLineAtlas P)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts K₁ (secondCut τ h₁ h₁₂ h₂) f) e₂ w) =
      ‖τ.value‖ / ‖w‖ ^ 2 *
        Complex.normSq (neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f (τ.value / w)) := by
  obtain ⟨hw0, -, -⟩ := second_facts h₁ h₁₂ h₂ hw hw1
  rw [(coeff_ev_second B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ f K₁ hw hw1).eq_of_nhds,
    Complex.normSq_mul, normSq_root_div hw0]

include h₁ h₁₂ h₂ in
theorem flat_pos_second {w : ℂ} (hw : ‖τ.value‖ / ρ₁ ≤ ‖w‖) (hw1 : ‖w‖ < 1) :
    0 < (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂).weight (Sum.inr ()) (τ.value / w) := by
  obtain ⟨-, hn, -⟩ := second_facts h₁ h₁₂ h₂ hw hw1
  apply (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂).positive
  change _ ∈ (differentialChart B τ S (Sum.inr ())).target
  rw [inr_target]; exact hn

theorem sqrt_mul_sq_inv {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    1 / Real.sqrt (a * s ^ 2) = 1 / Real.sqrt a / s := by
  rw [Real.sqrt_mul ha.le, Real.sqrt_sq hs.le]; field_simp

theorem dbarDensity_second (k₂ : Real.sqrt 2 * capRadius L < ‖τ.value‖ / ρ₁) {w : ℂ}
    (hw : ‖τ.value‖ / ρ₁ ≤ ‖w‖) (hw1 : ‖w‖ < 1) :
    complexFibreLineDbarEnergyDensity (spinLineAtlas P)
        (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts K₁ (secondCut τ h₁ h₁₂ h₂) f) e₂ w =
      swapJacobian τ w *
        complexFibreLineDbarEnergyDensity (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f (Sum.inr ()) (τ.value / w) := by
  obtain ⟨hw0, -, -⟩ := second_facts h₁ h₁₂ h₂ hw hw1
  have ha := flat_pos_second B S e₁ e₂ he₁ he₂ hcharts A h₁ h₁₂ h₂ hw hw1
  have hs : 0 < ‖τ.value‖ / ‖w‖ ^ 2 :=
    div_pos (norm_pos_iff.mpr τ.nonzero) (pow_pos (norm_pos_iff.mpr hw0) 2)
  unfold complexFibreLineDbarEnergyDensity
  rw [dbarCoeff_second B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ f K₁ hw hw1]
  change spinFrameMetric (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L) e₂ w * _ =
    _ * (spinFrameMetric (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂) (Sum.inr ())
      (τ.value / w) * _)
  rw [spinFrameMetric, spinFrameMetric, ← second_metric_eq B S e₁ e₂ he₁ he₂ hcharts A L h₁ h₁₂ h₂
    k₂ hw hw1, swapJacobian_eq_sq hw0, sqrt_mul_sq_inv ha hs]
  field_simp

theorem scalarDensity_second (k₂ : Real.sqrt 2 * capRadius L < ‖τ.value‖ / ρ₁) {w : ℂ}
    (hw : ‖τ.value‖ / ρ₁ ≤ ‖w‖) (hw1 : ‖w‖ < 1) :
    complexFibreLineScalarEnergyDensity (spinLineAtlas P)
        (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
        (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts K₁ (secondCut τ h₁ h₁₂ h₂) f) e₂ w =
      swapJacobian τ w *
        complexFibreLineScalarEnergyDensity (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f (Sum.inr ()) (τ.value / w) := by
  obtain ⟨hw0, -, -⟩ := second_facts h₁ h₁₂ h₂ hw hw1
  have ha := flat_pos_second B S e₁ e₂ he₁ he₂ hcharts A h₁ h₁₂ h₂ hw hw1
  have hs : 0 < ‖τ.value‖ / ‖w‖ ^ 2 :=
    div_pos (norm_pos_iff.mpr τ.nonzero) (pow_pos (norm_pos_iff.mpr hw0) 2)
  unfold complexFibreLineScalarEnergyDensity
  rw [coeff_second B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ f K₁ hw hw1]
  change (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₂ w *
      (spinFrameMetric (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L) e₂ w * _) =
    _ * ((flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂).weight (Sum.inr ()) (τ.value / w) *
      (spinFrameMetric (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂) (Sum.inr ())
        (τ.value / w) * _))
  rw [spinFrameMetric, spinFrameMetric, ← second_metric_eq B S e₁ e₂ he₁ he₂ hcharts A L h₁ h₁₂ h₂
    k₂ hw hw1, swapJacobian_eq_sq hw0, sqrt_mul_sq_inv ha hs]
  field_simp

end Density

end ArithCoh.Jorgenson.Gluing.ExteriorTransfer
