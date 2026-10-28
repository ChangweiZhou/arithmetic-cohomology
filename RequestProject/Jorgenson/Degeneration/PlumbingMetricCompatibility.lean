module

public import RequestProject.Jorgenson.Degeneration.PlumbingMetricOverlap

/-! # Exact compatibility of the fixed exterior metric and annular graft -/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Degeneration.Conformal

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

/-- The overlap transition written using the smaller exterior coordinates. -/
def metricReadTransition (B : BaseCharts X) (τ : Parameter) (i : BaseMetricIndex X) :=
  (restrictionChart baseMetricChart B.metricExterior B.metricExterior_nonempty i).symm.trans
    ((metricOverlap B τ).trans (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty))

theorem metricRead_neck_mem (B : BaseCharts X) (τ : Parameter) (i : BaseMetricIndex X) (z : ℂ) :
    metricReadTransition B τ i z ∈ τ.neck :=
  (metricOverlap B τ
    ((restrictionChart baseMetricChart B.metricExterior B.metricExterior_nonempty i).symm z)).property

/-- On the first branch the actual transition equals the base coordinate
transition on a neighborhood, so its actual derivative also agrees. -/
theorem metricRead_first_eventually (B : BaseCharts X) (τ : Parameter) (i : BaseMetricIndex X)
    {z : ℂ} (hz : z ∈ (metricReadTransition B τ i).source)
    (hb : metricExteriorToExterior B
      ((restrictionChart baseMetricChart B.metricExterior B.metricExterior_nonempty i).symm z) ∈
        (firstBranch B τ).source) :
    (metricReadTransition B τ i : ℂ → ℂ) =ᶠ[𝓝 z] (i.val.symm.trans B.first) := by
  let f := restrictionChart baseMetricChart B.metricExterior B.metricExterior_nonempty i
  have hopen : IsOpen ((metricExteriorToExterior B) ⁻¹' (firstBranch B τ).source) :=
    (firstBranch B τ).open_source.preimage (metricExteriorToExterior_openEmbedding B).continuous
  have hmem : ∀ᶠ w in 𝓝 z, w ∈ f.target ∩ f.symm ⁻¹'
      ((metricExteriorToExterior B) ⁻¹' (firstBranch B τ).source) :=
    (f.isOpen_inter_preimage_symm hopen).mem_nhds ⟨hz.1, hb⟩
  filter_upwards [hmem] with w hw
  have hv : ((f.symm w : B.metricExterior) : X) = i.val.symm w :=
    i.val.subtypeRestr_symm_apply B.metricExterior_nonempty hw.1
  change ((metricOverlap B τ (f.symm w) : τ.neck) : ℂ) = B.first (i.val.symm w)
  rw [metricOverlap_first_apply B τ (f.symm w) hw.2, hv]

theorem metricRead_second_eventually (B : BaseCharts X) (τ : Parameter) (i : BaseMetricIndex X)
    {z : ℂ} (hz : z ∈ (metricReadTransition B τ i).source)
    (hb : metricExteriorToExterior B
      ((restrictionChart baseMetricChart B.metricExterior B.metricExterior_nonempty i).symm z) ∈
        (secondBranch B τ).source) :
    (metricReadTransition B τ i : ℂ → ℂ) =ᶠ[𝓝 z] (neckSwap τ ∘ (i.val.symm.trans B.second)) := by
  let f := restrictionChart baseMetricChart B.metricExterior B.metricExterior_nonempty i
  have hopen : IsOpen ((metricExteriorToExterior B) ⁻¹' (secondBranch B τ).source) :=
    (secondBranch B τ).open_source.preimage (metricExteriorToExterior_openEmbedding B).continuous
  have hmem : ∀ᶠ w in 𝓝 z, w ∈ f.target ∩ f.symm ⁻¹'
      ((metricExteriorToExterior B) ⁻¹' (secondBranch B τ).source) :=
    (f.isOpen_inter_preimage_symm hopen).mem_nhds ⟨hz.1, hb⟩
  filter_upwards [hmem] with w hw
  have hv : ((f.symm w : B.metricExterior) : X) = i.val.symm w :=
    i.val.subtypeRestr_symm_apply B.metricExterior_nonempty hw.1
  change ((metricOverlap B τ (f.symm w) : τ.neck) : ℂ) = τ.value / B.second (i.val.symm w)
  rw [metricOverlap_second_apply B τ (f.symm w) hw.2, hv]

/-- The second end's metric pulls back exactly to its fixed base coefficient. -/
theorem neck_second_pullback (τ : Parameter) (A₁ A₂ : ℂ → ℝ) {w : ℂ} (hw : w ∈ τ.neck)
    (hr : (1 / 2 : ℝ) ≤ ‖w‖) :
    neckDensity τ A₁ A₂ (neckSwap τ w) * swapJacobian τ w = A₂ w := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp ((norm_nonneg τ.value).trans_lt hw.1)
  have h := neckDensity_transform τ A₂ A₁ hw0
  rwa [neckDensity_outer τ A₂ A₁ hw hr] at h

/-- The forward tensor law on the actual metric-cover overlap, proved from
the fixed base metric and the exact two end matches. -/
theorem metricRead_density (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) {z : ℂ} (i : BaseMetricIndex X)
    (hz : z ∈ (metricReadTransition B τ i).source) :
    A.weight i z = Complex.normSq (deriv (metricReadTransition B τ i) z) *
      neckDensity τ (A.weight ⟨B.first,hfirst⟩) (A.weight ⟨B.second,hsecond⟩)
        (metricReadTransition B τ i z) := by
  let f := restrictionChart baseMetricChart B.metricExterior B.metricExterior_nonempty i
  let R := metricReadTransition B τ i
  let i₁ : BaseMetricIndex X := ⟨B.first,hfirst⟩
  let i₂ : BaseMetricIndex X := ⟨B.second,hsecond⟩
  let A₁ := A.weight i₁
  let A₂ := A.weight i₂
  have hf : z ∈ f.target := hz.1
  have hv : ((f.symm z : B.metricExterior) : X) = i.val.symm z :=
    i.val.subtypeRestr_symm_apply B.metricExterior_nonempty hf
  have htarget : z ∈ i.val.target := i.val.subtypeRestr_target_subset B.metricExterior_nonempty hf
  rcases metricOverlap_cases B τ (f.symm z) hz.2.1 with hb | hb
  · have hp : ((f.symm z : B.metricExterior) : X) ∈ B.first.source :=
      (firstBranch_source B τ (metricExteriorToExterior B (f.symm z)) hb).1
    have hbase : z ∈ (transition baseMetricChart i i₁).source := by
      change z ∈ i.val.target ∧ i.val.symm z ∈ B.first.source
      exact ⟨htarget, by rwa [← hv]⟩
    have he := metricRead_first_eventually B τ i hz hb
    have hr : (1 / 2 : ℝ) ≤ ‖R z‖ := by
      rw [he.eq_of_nhds]
      change (1 / 2 : ℝ) ≤ ‖B.first (i.val.symm z)‖
      rw [← hv]
      exact (metricExterior_first_norm B (f.symm z) hp).le
    rw [he.deriv_eq, neckDensity_outer τ A₁ A₂ (metricRead_neck_mem B τ i z) hr, he.eq_of_nhds]
    exact A.transform i i₁ z hbase
  · have hp : ((f.symm z : B.metricExterior) : X) ∈ B.second.source :=
      (secondBranch_source B τ (metricExteriorToExterior B (f.symm z)) hb).1
    have hbase : z ∈ (transition baseMetricChart i i₂).source := by
      change z ∈ i.val.target ∧ i.val.symm z ∈ B.second.source
      exact ⟨htarget, by rwa [← hv]⟩
    let w := B.second (i.val.symm z)
    have hr : (1 / 2 : ℝ) < ‖w‖ := by
      change (1 / 2 : ℝ) < ‖B.second (i.val.symm z)‖
      rw [← hv]
      exact metricExterior_second_norm B (f.symm z) hp
    have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have hw : w ∈ τ.neck := by
      constructor
      · linarith [τ.small]
      · change ‖B.second (i.val.symm z)‖ < 1
        rw [← hv]
        exact (secondBranch_source B τ (metricExteriorToExterior B (f.symm z)) hb).2
    have he := metricRead_second_eventually B τ i hz hb
    have hd := ((neckSwap_hasDerivAt τ hw0).comp z
      (transition_hasDerivAt baseMetricChart A.holomorphic i i₂ hbase)).congr_of_eventuallyEq he
    have hj : Complex.normSq (-τ.value / w ^ 2) = swapJacobian τ w := by
      rw [Complex.normSq_eq_norm_sq]
      simp only [swapJacobian, neg_div, norm_neg]
    have hread : R z = neckSwap τ w := he.eq_of_nhds
    have hder : deriv R z = (-τ.value / w ^ 2) * deriv (transition baseMetricChart i i₂) z := hd.deriv
    change A.weight i z = Complex.normSq (deriv R z) * neckDensity τ A₁ A₂ (R z)
    rw [hder, Complex.normSq_mul, hj, hread, A.transform i i₂ z hbase]
    have hm := neck_second_pullback τ A₁ A₂ hw hr.le
    change Complex.normSq (deriv (transition baseMetricChart i i₂) z) * A₂ w =
      swapJacobian τ w * Complex.normSq (deriv (transition baseMetricChart i i₂) z) *
        neckDensity τ A₁ A₂ (neckSwap τ w)
    rw [← hm]
    ring

/-- The tensor law above is the law for the actual lifted charts of the
unchanged fiber, not only for an auxiliary coordinate composition. -/
theorem metric_cross_density (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (i : BaseMetricIndex X) {z : ℂ}
    (hz : z ∈ (transition (metricChart B τ) (Sum.inl i) (Sum.inr ())).source) :
    A.weight i z = Complex.normSq (deriv (transition (metricChart B τ) (Sum.inl i) (Sum.inr ())) z) *
      neckDensity τ (A.weight ⟨B.first,hfirst⟩) (A.weight ⟨B.second,hsecond⟩)
        (transition (metricChart B τ) (Sum.inl i) (Sum.inr ()) z) := by
  have he := metric_cross_transition B τ i
  change transition (metricChart B τ) (Sum.inl i) (Sum.inr ()) ≈ metricReadTransition B τ i at he
  have hr : z ∈ (metricReadTransition B τ i).source := by rw [← he.1]; exact hz
  have hv : transition (metricChart B τ) (Sum.inl i) (Sum.inr ()) z = metricReadTransition B τ i z := he.2 hz
  have hev : (transition (metricChart B τ) (Sum.inl i) (Sum.inr ()) : ℂ → ℂ) =ᶠ[𝓝 z]
      metricReadTransition B τ i := by
    filter_upwards [(transition (metricChart B τ) (Sum.inl i) (Sum.inr ())).open_source.mem_nhds hz] with w hw
    exact he.2 hw
  rw [hev.deriv_eq, hv]
  exact metricRead_density B τ hfirst hsecond A i hr

end ArithCoh.Jorgenson.Degeneration.Plumbing
