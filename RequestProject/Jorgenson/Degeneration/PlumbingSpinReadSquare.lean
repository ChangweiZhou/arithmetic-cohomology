module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinClutching

/-! The literal exterior-to-neck spin coefficient squares to the inverse of
the derivative of the SAME actual coordinate transition, on both true branches. -/
@[expose] public noncomputable section
open Set Topology Filter
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface Conformal SpinGeometry Differentials
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)

def spinReadTransition (i : S.ι) : OpenPartialHomeomorph ℂ ℂ :=
  ((S.chart i).subtypeRestr B.exterior_nonempty).symm.trans
    ((overlap B τ).trans (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty))

theorem spinRead_first_eventually (i : S.ι) {z : ℂ}
    (hz : z ∈ (spinReadTransition B τ S i).source)
    (hb : ((S.chart i).subtypeRestr B.exterior_nonempty).symm z ∈ (firstBranch B τ).source) :
    (spinReadTransition B τ S i : ℂ → ℂ) =ᶠ[𝓝 z] (S.chart i).symm.trans B.first := by
  let f := (S.chart i).subtypeRestr B.exterior_nonempty
  have hmem : ∀ᶠ w in 𝓝 z, w ∈ f.target ∩ f.symm ⁻¹' (firstBranch B τ).source :=
    (f.isOpen_inter_preimage_symm (firstBranch B τ).open_source).mem_nhds ⟨hz.1,hb⟩
  filter_upwards [hmem] with w hw
  have hv : ((f.symm w : B.exterior) : X) = (S.chart i).symm w :=
    (S.chart i).subtypeRestr_symm_apply B.exterior_nonempty hw.1
  change ((overlap B τ (f.symm w) : τ.neck) : ℂ) = B.first ((S.chart i).symm w)
  rw [overlap_first B τ (f.symm w) hw.2,firstBranch_apply B τ (f.symm w) hw.2, hv]

theorem spinRead_second_eventually (i : S.ι) {z : ℂ}
    (hz : z ∈ (spinReadTransition B τ S i).source)
    (hb : ((S.chart i).subtypeRestr B.exterior_nonempty).symm z ∈ (secondBranch B τ).source) :
    (spinReadTransition B τ S i : ℂ → ℂ) =ᶠ[𝓝 z]
      (neckSwap τ ∘ (S.chart i).symm.trans B.second) := by
  let f := (S.chart i).subtypeRestr B.exterior_nonempty
  have hmem : ∀ᶠ w in 𝓝 z, w ∈ f.target ∩ f.symm ⁻¹' (secondBranch B τ).source :=
    (f.isOpen_inter_preimage_symm (secondBranch B τ).open_source).mem_nhds ⟨hz.1,hb⟩
  filter_upwards [hmem] with w hw
  have hv : ((f.symm w : B.exterior) : X) = (S.chart i).symm w :=
    (S.chart i).subtypeRestr_symm_apply B.exterior_nonempty hw.1
  change ((overlap B τ (f.symm w) : τ.neck) : ℂ) = τ.value / B.second ((S.chart i).symm w)
  rw [overlap_second B τ (f.symm w) hw.2,secondBranch_apply B τ (f.symm w) hw.2, hv]

theorem spinRead_clutching_square_inverse (P : SpinAtlas S) (e₁ e₂ : S.ι)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second) (i : S.ι)
    {z : ℂ} (hz : z ∈ (spinReadTransition B τ S i).source) :
    spinClutching B τ S P e₁ e₂ i
        (((S.chart i).subtypeRestr B.exterior_nonempty).symm z) ^ 2 *
      deriv (spinReadTransition B τ S i) z = 1 := by
  let f := (S.chart i).subtypeRestr B.exterior_nonempty
  let x := f.symm z
  have hv : (x : X) = (S.chart i).symm z :=
    (S.chart i).subtypeRestr_symm_apply B.exterior_nonempty hz.1
  have hi : (x : X) ∈ (S.chart i).source := by
    have hh := f.map_target hz.1
    simpa only [f,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using hh
  have ht : z ∈ (S.chart i).target := (S.chart i).subtypeRestr_target_subset B.exterior_nonempty hz.1
  have hb : x ∈ (overlap B τ).source := hz.2.1
  rw [overlap_source] at hb
  rcases hb with hb | hb
  · have hp : (x : X) ∈ (S.chart e₁).source := by
      rw [he₁]; exact (firstBranch_source B τ x hb).1
    have hmem : (S.chart i).symm z ∈ (S.chart e₁).source := hv ▸ hp
    have hbase : z ∈ (transition S.chart i e₁).source := by
      simpa only [transition,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.symm_symm,mem_preimage] using And.intro ht hmem
    have hv' : transition S.chart i e₁ z = (S.chart e₁) (x : X) := by
      change (S.chart e₁) ((S.chart i).symm z) = _
      rw [← hv]
    have hinv := transition_deriv_inverse S.chart S.holo i e₁ hbase
    rw [hv'] at hinv
    have he := spinRead_first_eventually B τ S i hz hb
    rw [← he₁] at he
    rw [spinClutching_first B τ S P e₁ e₂ i x hb,P.square i e₁ (x : X) ⟨hi,hp⟩,he.deriv_eq]
    exact hinv
  · have hp : (x : X) ∈ (S.chart e₂).source := by
      rw [he₂]; exact (secondBranch_source B τ x hb).1
    have hmem : (S.chart i).symm z ∈ (S.chart e₂).source := hv ▸ hp
    have hbase : z ∈ (transition S.chart i e₂).source := by
      simpa only [transition,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.symm_symm,mem_preimage] using And.intro ht hmem
    let w := (S.chart e₂) (x : X)
    have hw0 : w ≠ 0 := by
      apply norm_ne_zero_iff.mp
      have hn : (1 / 4 : ℝ) < ‖w‖ := by
        simpa only [w,he₂] using B.exterior_norm_second x ((secondBranch_source B τ x hb).1)
      exact ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hn)
    have hv' : transition S.chart i e₂ z = w := by
      change (S.chart e₂) ((S.chart i).symm z) = _
      rw [← hv]
    have hinv := transition_deriv_inverse S.chart S.holo i e₂ hbase
    rw [hv'] at hinv
    have he := spinRead_second_eventually B τ S i hz hb
    rw [← he₂] at he
    have hd₁ := neckSwap_hasDerivAt τ hw0
    rw [← hv'] at hd₁
    have hd := (hd₁.comp z (transition_hasDerivAt S.chart S.holo i e₂ hbase)).congr_of_eventuallyEq he
    have hr : (w / neckSpinRoot τ) ^ 2 * (-τ.value / w ^ 2) = 1 := by
      rw [div_pow,neckSpinRoot_square]
      field_simp [hw0,τ.nonzero]
    rw [spinClutching_second B τ S P e₁ e₂ i x hb,mul_pow,P.square i e₂ (x : X) ⟨hi,hp⟩,hd.deriv]
    rw [hv',← he₂]
    change ((w / neckSpinRoot τ) ^ 2 * deriv (transition S.chart e₂ i) w) *
      ((-τ.value / w ^ 2) * deriv (transition S.chart i e₂) z) = 1
    calc
      _ = ((w / neckSpinRoot τ) ^ 2 * (-τ.value / w ^ 2)) *
        (deriv (transition S.chart e₂ i) w * deriv (transition S.chart i e₂) z) := by ring
      _ = 1 := by rw [hr,hinv,one_mul]

end ArithCoh.Jorgenson.Degeneration.Plumbing
