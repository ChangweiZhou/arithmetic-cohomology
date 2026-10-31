module

public import RequestProject.Jorgenson.Gluing.CollarDtNDensityChart
public import RequestProject.Jorgenson.Gluing.CollarDtNRestrictionSplit
public import RequestProject.Jorgenson.Surface.AtlasPort.GlobalChartTestCoefficients
public import RequestProject.Jorgenson.Surface.AtlasPort.LocalizedChartTestPairing

/-!
# The annulus `H¹₀`-density `hDa` and `R = R_out + 2π • annulusDtNOp` (gluing route, B6)

Discharges the annulus density hypothesis `hDa` of `nsTwoCircle_R_eq_add_annulus`:

* `globalChartTest_supp`: the global section `complexFibreGlobalChartTestSection 𝔛 j U` of a chart
  test function `U` with `tsupport U ⊆ R` has coefficient and ∂̄-coefficient vanishing, in every
  chart `i`, off `regionPull 𝔛 j R i`;
* `annTestFn`: the chart test function `annTest (log ρ₁) s ψ` of a smooth finite synthesis
  (support in the closed annulus `annTestK ⊆` open annulus `⊆` neck target);
* `annSmooth_annTest`: the annulus section of the resulting global section is the finite
  synthesis (`ΦVa_eq_of_eqOn`, `cylFrame_annTest`, uniqueness of the partials);
* **`nsAnn_hDa`**: every zero-trace `w ∈ Va ½ L` is a limit of `ΦVa (annSmooth f)` with `f`
  supported in the open annulus (`exists_smooth_finSynth_near`);
* **`nsTwoCircle_R_eq_add_annulus'`**: `R = R_out + 2π • annulusDtNOp` assuming only the outside
  density `hDo`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Distributions
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### Global sections of chart tests supported in a region -/

section Generic

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

/-- The ∂̄-coefficient of the extension of a chart test vanishes at `z` if the chart point of `z`
is off the (compact) image of the support. -/
theorem dbarCoeff_globalChartTest_eq_zero_of (j i : 𝔛.ι)
    (U : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ)) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target)
    (hs : (complexFibreLineFrameChart 𝔛 i).symm z ∉
      (complexFibreLineFrameChart 𝔛 j).symm '' tsupport U) :
    complexFibreOriginalLineDbarCoefficient 𝔛 (complexFibreGlobalChartTestSection 𝔛 j U) i z = 0 := by
  classical
  let φi := complexFibreLineFrameChart 𝔛 i
  let φj := complexFibreLineFrameChart 𝔛 j
  let S := φj.symm '' tsupport U
  have hS : IsCompact S := U.hasCompactSupport.image_of_continuousOn
    (φj.symm.continuousOn.mono U.tsupport_subset)
  have he : ∀ᶠ w in 𝓝 z, φi.symm w ∉ S :=
    (φi.continuousAt_symm hz) (hS.isClosed.isOpen_compl.mem_nhds hs)
  have ht : ∀ᶠ w in 𝓝 z, w ∈ φi.target := φi.open_target.mem_nhds hz
  have hzero : complexFibreOriginalLineCoefficient 𝔛 (complexFibreGlobalChartTestSection 𝔛 j U) i
      =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) := by
    filter_upwards [he, ht] with w hw hwt
    rw [complexFibreOriginalLineCoefficient_globalChartTest]
    exact complexFibreChartTestCoefficient_zero_off 𝔛 j i U hwt hw
  rw [complexFibreOriginalLineDbarCoefficient_eq_localDbar 𝔛 _ i hz, ArithCoh.Archimedean.localDbar,
    hzero.fderiv_eq]
  simp

/-- **Chart tests supported in `R` give sections supported in the pull-backs of `R`.** -/
theorem globalChartTest_supp (j : 𝔛.ι) (U : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ)) {R : Set ℂ}
    (hR : tsupport U ⊆ R) (i : 𝔛.ι) (z : ℂ) (hz : z ∉ regionPull 𝔛 j R i) :
    complexFibreOriginalLineCoefficient 𝔛 (complexFibreGlobalChartTestSection 𝔛 j U) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient 𝔛 (complexFibreGlobalChartTestSection 𝔛 j U) i z = 0 := by
  classical
  let φi := complexFibreLineFrameChart 𝔛 i
  let φj := complexFibreLineFrameChart 𝔛 j
  constructor
  · rw [complexFibreOriginalLineCoefficient_globalChartTest]
    unfold complexFibreChartTestCoefficient
    by_cases ho : z ∈ (φi.symm.trans φj).source
    · have hnot : (φi.symm.trans φj) z ∉ tsupport U := fun h => hz ⟨ho, hR h⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    · rw [complexFibreLineFrameCoefficient_eq_zero_off_overlap 𝔛 i j z ho, zero_mul]
  · by_cases hzt : z ∈ φi.target
    · refine dbarCoeff_globalChartTest_eq_zero_of 𝔛 j i U hzt ?_
      rintro ⟨w, hw, heq⟩
      apply hz
      have hwt : w ∈ φj.target := U.tsupport_subset hw
      have hsrc : φi.symm z ∈ φj.source := heq ▸ φj.map_target hwt
      refine ⟨⟨hzt, hsrc⟩, ?_⟩
      change φj (φi.symm z) ∈ R
      rw [← heq, φj.right_inv hwt]
      exact hR hw
    · unfold complexFibreOriginalLineDbarCoefficient
      rw [dif_neg hzt]

/-- **The chart test function of a smooth finite synthesis.** -/
def annTestFn (j : 𝔛.ι) {c L δ : ℝ} (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) (hcL : L + c ≤ 0) (hδ : 0 < δ)
    (hψs : ∀ n, ContDiff ℝ ∞ (ψ n)) (hψ0 : ∀ n, ∀ t, t ∉ Ioo δ (L - δ) → ψ n t = 0)
    (hK : annTestK c L δ ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ) :=
  ⟨annTest c s ψ, contDiff_annTest hcL hδ hψs hψ0,
    HasCompactSupport.intro (isCompact_annTestK c L δ) fun _ hz =>
      annTest_eq_zero hcL hδ.le hψ0 fun h => hz ⟨h.1.le, h.2.le⟩,
    (tsupport_annTest_subset hcL hδ.le hψ0).trans hK⟩

theorem annTestFn_apply (j : 𝔛.ι) {c L δ : ℝ} (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) (hcL : L + c ≤ 0)
    (hδ : 0 < δ) (hψs) (hψ0) (hK) (z : ℂ) :
    annTestFn 𝔛 j (c := c) (L := L) (δ := δ) s ψ hcL hδ hψs hψ0 hK z = annTest c s ψ z := rfl

theorem tsupport_annTestFn (j : 𝔛.ι) {c L δ : ℝ} (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) (hcL : L + c ≤ 0)
    (hδ : 0 < δ) (hψs) (hψ0) (hK) :
    tsupport (annTestFn 𝔛 j (c := c) (L := L) (δ := δ) s ψ hcL hδ hψs hψ0 hK) ⊆ annTestK c L δ :=
  tsupport_annTest_subset hcL hδ.le hψ0

end Generic

/-! ### The NS neck annulus -/

section Density

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open scoped Manifold

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
variable {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

include h₁ h₁₂ h₂ in
/-- The support annulus of a synthesis supported in `(δ, L − δ)` lies in the open annulus. -/
theorem annTestK_subset_openAnn {δ : ℝ} (hδ : 0 < δ) :
    annTestK (Real.log ρ₁) (Real.log (ρ₂ / ρ₁)) δ ⊆ openAnnRegion ρ₁ ρ₂ := by
  have hρ₁ := ρ₁_pos τ h₁.le
  have hρ₂ : 0 < ρ₂ := hρ₁.trans h₁₂
  have hadd := annLength_add τ h₁.le h₁₂
  intro z hz
  refine ⟨?_, ?_⟩
  · have : ρ₁ < Real.exp (Real.log ρ₁ + δ) := by
      rw [Real.exp_add, Real.exp_log hρ₁]
      exact lt_mul_of_one_lt_right hρ₁ (Real.one_lt_exp_iff.mpr hδ)
    exact lt_of_lt_of_le this hz.1
  · have : Real.exp (Real.log ρ₁ + (Real.log (ρ₂ / ρ₁) - δ)) < ρ₂ := by
      rw [show Real.log ρ₁ + (Real.log (ρ₂ / ρ₁) - δ) = Real.log ρ₂ - δ by linarith,
        Real.exp_sub, Real.exp_log hρ₂]
      exact div_lt_self hρ₂ (Real.one_lt_exp_iff.mpr hδ)
    exact lt_of_le_of_lt hz.2 this

include h₁ h₁₂ h₂ in
theorem annTestK_subset_target {δ : ℝ} (hδ : 0 < δ) :
    annTestK (Real.log ρ₁) (Real.log (ρ₂ / ρ₁)) δ ⊆ (complexFibreLineFrameChart
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ())).target :=
  ((annTestK_subset_openAnn τ h₁ h₁₂ h₂ hδ).trans (openAnnRegion_subset ρ₁ ρ₂)).trans
    (annRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts h₁.le h₁₂ h₂.le)

include h₁ h₁₂ h₂ in
theorem annLength_add_log_nonpos : Real.log (ρ₂ / ρ₁) + Real.log ρ₁ ≤ 0 := by
  rw [annLength_add τ h₁.le h₁₂]
  exact (Real.log_neg (ρ₁_pos τ h₁.le |>.trans h₁₂) (by linarith)).le

include h₁ h₁₂ h₂ in
/-- **The global section of a smooth finite synthesis** (extension by zero from the neck chart). -/
def annDensitySection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hψs : ∀ n, ContDiff ℝ ∞ (ψ n))
    (hψ0 : ∀ n, ∀ t, t ∉ Ioo δ (Real.log (ρ₂ / ρ₁) - δ) → ψ n t = 0) :
    ComplexFibreLineEnergySection (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) :=
  (complexFibreLineEnergySectionEquiv _ _ _ _).symm
    (complexFibreGlobalChartTestSection (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ())
      (annTestFn (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ()) s ψ (annLength_add_log_nonpos τ h₁ h₁₂ h₂) hδ hψs hψ0
        (annTestK_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ hδ)))

theorem annDensitySection_equiv (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ) (hψs) (hψ0) :
    complexFibreLineEnergySectionEquiv _ _ _ _
        (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ s ψ hδ hψs hψ0) =
      complexFibreGlobalChartTestSection (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ())
        (annTestFn (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ()) s ψ (annLength_add_log_nonpos τ h₁ h₁₂ h₂) hδ hψs hψ0
          (annTestK_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ hδ)) :=
  LinearEquiv.apply_symm_apply _ _

/-- **The section is supported in the open annulus**, in every chart. -/
theorem annDensitySection_supp (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ) (hψs) (hψ0) :
    ∀ i z, z ∉ regionPull (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
        (Sum.inr ()) (openAnnRegion ρ₁ ρ₂) i →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _
        (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ s ψ hδ hψs hψ0)) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _
        (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ s ψ hδ hψs hψ0)) i z = 0 := by
  intro i z hz
  have hR := (tsupport_annTestFn (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ())
    s ψ (annLength_add_log_nonpos τ h₁ h₁₂ h₂) hδ hψs hψ0
    (annTestK_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ hδ)).trans
    (annTestK_subset_openAnn τ h₁ h₁₂ h₂ hδ)
  have key := globalChartTest_supp (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    (Sum.inr ()) _ hR i z hz
  rw [annDensitySection_equiv]
  exact key

/-- The value part of the annulus triple of the section is the synthesis, on the whole strip. -/
theorem annG_annDensitySection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ) (hψs) (hψ0)
    {t : ℝ} (ht : t + Real.log ρ₁ ∈ neckStrip τ) (θ : ℝ) :
    annG B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log ρ₁) (complexFibreLineEnergySectionEquiv _ _ _ _
        (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ s ψ hδ hψs hψ0)) t θ =
      (finSynth (1 / 2) s ψ (fun n => deriv (ψ n))).1 t θ := by
  rw [annG_of_mem B τ S P e₁ e₂ he₁ he₂ hcharts _ _ ht θ]
  have hmem := cyl_mem_target_of_strip B τ S P e₁ e₂ he₁ he₂ hcharts ht θ
  have hval : chartRep _ (complexFibreLineEnergySectionEquiv _ _ _ _
      (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ s ψ hδ hψs hψ0))
      (Sum.inr ()) (cyl (t + Real.log ρ₁) θ) = annTest (Real.log ρ₁) s ψ (cyl (t + Real.log ρ₁) θ) := by
    rw [chartRep_eq_coeff _ _ hmem, annDensitySection_equiv,
      complexFibreOriginalLineCoefficient_supportedChartTest_self]
    rfl
  have e : cylFrame (1 / 2) (chartRep _ (complexFibreLineEnergySectionEquiv _ _ _ _
      (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ s ψ hδ hψs hψ0)) (Sum.inr ()))
        (t + Real.log ρ₁) θ = cylFrame (1 / 2) (annTest (Real.log ρ₁) s ψ) (t + Real.log ρ₁) θ := by
    rw [cylFrame, cylFrame, hval]
  rw [e, cylFrame_annTest]
  rfl

theorem cylinderC1_finSynth_smooth {τ' a b : ℝ} (s : Finset ℤ) {ψ : ℤ → ℝ → ℂ}
    (hψs : ∀ n, ContDiff ℝ ∞ (ψ n)) :
    CylinderC1 τ' a b (finSynth τ' s ψ (fun n => deriv (ψ n))).1
      (finSynth τ' s ψ (fun n => deriv (ψ n))).2.1 (finSynth τ' s ψ (fun n => deriv (ψ n))).2.2 :=
  cylinderC1_finSynth (fun n _ t _ => ((hψs n).differentiable (by simp) t).hasDerivAt)
    (fun n _ => ((hψs n).continuous_deriv (by simp)).continuousOn)

/-- **The annulus section of the density section is the finite synthesis.** -/
theorem ΦVa_annSmooth_annDensitySection (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ) (hψs)
    (hψ0) (y : cylSub (1 / 2) (Real.log (ρ₂ / ρ₁)))
    (hy : (y : CylTriple) = finSynth (1 / 2) s ψ (fun n => deriv (ψ n))) :
    ΦVa _ _ (annSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
      (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ s ψ hδ hψs hψ0)) =
      ΦVa _ _ y := by
  have hρ₁ := ρ₁_pos τ h₁.le
  have hL := annLength_pos τ h₁ h₁₂ h₂
  have hadd := annLength_add τ h₁.le h₁₂
  have hτc := (log_ρ₁_mem τ h₁ h₁₂ h₂).1
  have hρ₂c := (log_ρ₂_mem τ h₁ h₁₂ h₂).2
  set f := complexFibreLineEnergySectionEquiv _ _ _ _
    (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ s ψ hδ hψs hψ0) with hf
  have hC := annTriple_cylinderC1 B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log ρ₁) f
  have hF := cylinderC1_finSynth_smooth (τ' := 1 / 2) (a := Real.log ‖τ.value‖ - Real.log ρ₁)
    (b := 0 - Real.log ρ₁) s hψs
  have hstrip : ∀ t ∈ Ioo (Real.log ‖τ.value‖ - Real.log ρ₁) (0 - Real.log ρ₁),
      t + Real.log ρ₁ ∈ neckStrip τ := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hG : ∀ t ∈ Ioo (Real.log ‖τ.value‖ - Real.log ρ₁) (0 - Real.log ρ₁), ∀ θ,
      annG B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log ρ₁) f t θ =
        (finSynth (1 / 2) s ψ (fun n => deriv (ψ n))).1 t θ := fun t ht θ =>
    annG_annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ s ψ hδ hψs hψ0
      (hstrip t ht) θ
  refine ΦVa_eq_of_eqOn hL.le _ y fun t ht θ => ?_
  have htI : t ∈ Ioo (Real.log ‖τ.value‖ - Real.log ρ₁) (0 - Real.log ρ₁) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hy]
  change annG B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log ρ₁) f t θ = _ ∧
    annGs B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log ρ₁) f t θ = _ ∧
    annGθ B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log ρ₁) f t θ = _
  refine ⟨hG t htI θ, ?_, ?_⟩
  · have h1 := hC.deriv_s t htI θ
    have h2 := hF.deriv_s t htI θ
    have heq : (fun t' => annG B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log ρ₁) f t' θ) =ᶠ[𝓝 t]
        (fun t' => (finSynth (1 / 2) s ψ (fun n => deriv (ψ n))).1 t' θ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htI) fun t' ht' => hG t' ht' θ
    exact h1.unique (h2.congr_of_eventuallyEq heq)
  · have h1 := hC.deriv_θ t htI θ
    have h2 := hF.deriv_θ t htI θ
    have heq : annG B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log ρ₁) f t =
        (finSynth (1 / 2) s ψ (fun n => deriv (ψ n))).1 t := funext (hG t htI)
    rw [heq] at h1
    exact h1.unique h2

/-- **`hDa`: annulus `H¹₀`-density.** Every zero-trace element of the annulus energy space is a
limit of annulus sections of smooth global sections supported (in every chart) in the open annulus
`ρ₁ < |z| < ρ₂` of the neck chart. -/
theorem nsAnn_hDa (w : Va (1 / 2) (Real.log (ρ₂ / ρ₁))) (hw : γVa _ _ w = 0) :
    w ∈ closure {x | ∃ f : ComplexFibreLineEnergySection
          (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A),
        (∀ i z, z ∉ regionPull (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
            (Sum.inr ()) (openAnnRegion ρ₁ ρ₂) i →
          complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z = 0 ∧
          complexFibreOriginalLineDbarCoefficient _
            (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z = 0) ∧
        ΦVa _ _ (annSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f) = x} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, ψ, δ, hδ, hψs, hψ0, y, hy, hwy⟩ :=
    exists_smooth_finSynth_near (annLength_pos τ h₁ h₁₂ h₂) w hw hε
  refine ⟨ΦVa _ _ y, ⟨annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ s ψ hδ hψs hψ0,
    annDensitySection_supp B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ s ψ hδ hψs hψ0,
    ΦVa_annSmooth_annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ s ψ hδ hψs hψ0
      y hy⟩, ?_⟩
  rw [dist_eq_norm]
  exact hwy

/-- **`R = N_out + 2π • annulusDtNOp` for the flat-neck NS two-circle form**, with the annulus
density `hDa` discharged (`nsAnn_hDa`); only the outside density `hDo` remains a hypothesis. -/
theorem nsTwoCircle_R_eq_add_annulus'
    (hDo : ∀ w, (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ w = 0 →
      w ∈ closure {x | ∃ f : ComplexFibreLineEnergySection
          (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A),
        (∀ z ∈ closedAnnRegion ρ₁ ρ₂,
          complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f)
            (Sum.inr ()) z = 0 ∧
          complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f)
            (Sum.inr ()) z = 0) ∧
        nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f) = x})
    {μ : ℝ} (hμ : 0 < μ) :
    (plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)).R μ =
      (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ +
        (2 * π) • annulusDtNOp (1 / 2) μ (Real.log (ρ₂ / ρ₁)) :=
  nsTwoCircle_R_eq_add_annulus B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
    (nsAnn_hDa B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂) hDo hμ

end Density

end ArithCoh.Jorgenson.Gluing.CollarDtN
