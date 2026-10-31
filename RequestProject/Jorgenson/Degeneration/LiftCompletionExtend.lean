module

public import RequestProject.Jorgenson.Degeneration.LiftCompletionNormalize

/-!
# Regular exterior differentials extend across the marked disks

Generic (surface `X`, atlas `S`, marked charts `B` at the atlas indices `e₁ e₂`): a differential
on the exterior of the two deleted disks which is regular at the punctures
(`RegularFixedExterior`: its coefficients in the marked charts agree on the annuli with
functions `f 0`, `f 1` holomorphic on the unit disk) is the restriction of a global differential.
The global coefficients are glued: in a chart `i`, at a point of the open unit disk of the
first (second) marked chart, the pull-back `T' (f 0 ∘ T)` of `f 0` (`f 1`) by the transition
`T`; elsewhere (hence in the exterior) the coefficient of the exterior differential.

* `mem_openAtlas_target`, `openAtlas_coefficient_transform`;
* **`extendsRegular : ExtendsRegular B S e₁ e₂`**.
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.LiftCompletion

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Conformal

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {S : FiniteHolAtlas X}

theorem mem_openAtlas_target {U : TopologicalSpace.Opens X} (hU : Nonempty U) {i : S.ι} {z : ℂ} :
    z ∈ ((openAtlas S U hU).chart i).target ↔
      z ∈ (S.chart i).target ∧ (S.chart i).symm z ∈ (U : Set X) := by
  change z ∈ ((S.chart i).subtypeRestr hU).target ↔ _
  constructor
  · intro hz
    refine ⟨(S.chart i).subtypeRestr_target_subset hU hz, ?_⟩
    rw [← (S.chart i).subtypeRestr_symm_apply hU hz]
    exact (((S.chart i).subtypeRestr hU).symm z).2
  · rintro ⟨hz, hzU⟩
    have := (S.chart i).map_subtype_source hU (x := ⟨_, hzU⟩) ((S.chart i).map_target hz)
    simpa [(S.chart i).right_inv hz] using this

/-- The covector law of an exterior differential, in the transitions of the full atlas. -/
theorem openAtlas_coefficient_transform {U : TopologicalSpace.Opens X} (hU : Nonempty U)
    (η : Differential (openAtlas S U hU) ℂ) {i j : S.ι} {z : ℂ}
    (hz : z ∈ (transition S.chart i j).source) (hx : (S.chart i).symm z ∈ (U : Set X)) :
    coefficient η i z =
      deriv (transition S.chart i j) z * coefficient η j (transition S.chart i j z) := by
  let T := transition S.chart i j
  let R := transition (openAtlas S U hU).chart i j
  let V := (S.chart i).target ∩ (S.chart i).symm ⁻¹' (U : Set X)
  have heq : R ≈ T.restr V := (S.chart i).subtypeRestr_symm_trans_subtypeRestr hU (S.chart j)
  have hV : IsOpen V := (S.chart i).isOpen_inter_preimage_symm U.2
  have hr : z ∈ R.source := by
    rw [heq.1, OpenPartialHomeomorph.restr_source, hV.interior_eq]
    exact ⟨hz, hz.1, hx⟩
  have hev : (R : ℂ → ℂ) =ᶠ[𝓝 z] T := by
    filter_upwards [R.open_source.mem_nhds hr] with w hw
    exact heq.2 hw
  have h := coefficient_transform η i j hr
  change coefficient η i z = deriv R z • coefficient η j (R z) at h
  rw [h, hev.deriv_eq, heq.2 hr]
  rfl

/-- Differentiability of a pulled-back disk germ. -/
theorem pullback_differentiableAt {i j : S.ι} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ}
    (hz : z ∈ (transition S.chart i j).source)
    (hb : transition S.chart i j z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ
      (fun w => deriv (transition S.chart i j) w * f (transition S.chart i j w)) z := by
  have hT : DifferentiableOn ℂ (transition S.chart i j) (transition S.chart i j).source :=
    (groupoid_contDiff (S.holo i j)).differentiableOn (by simp)
  have hn : (transition S.chart i j).source ∈ 𝓝 z := (transition S.chart i j).open_source.mem_nhds hz
  apply DifferentiableAt.mul
  · exact ((hT.deriv (transition S.chart i j).open_source) z hz).differentiableAt hn
  · exact (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hb)).comp z
      ((hT z hz).differentiableAt hn)

variable {B : BaseCharts X} {e₁ e₂ : S.ι}

theorem deletedDisk_subset_unitDisk {e : OpenPartialHomeomorph X ℂ}
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) :
    deletedDisk e ⊆ e.source ∩ e ⁻¹' Metric.ball 0 1 := by
  rintro x ⟨w, hw, rfl⟩
  refine ⟨e.map_target (quarter_disk_subset he hw), ?_⟩
  rw [mem_preimage, e.right_inv (quarter_disk_subset he hw), mem_ball_zero_iff]
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  linarith

/-- **Regular exterior differentials are restrictions of global differentials.** -/
theorem extendsRegular (h₁ : S.chart e₁ = B.first) (h₂ : S.chart e₂ = B.second) :
    ExtendsRegular B S e₁ e₂ := by
  classical
  intro η hreg
  obtain ⟨f, hf, hf₁, hf₂⟩ := hreg
  let D₁ : Set X := (S.chart e₁).source ∩ (S.chart e₁) ⁻¹' Metric.ball 0 1
  let D₂ : Set X := (S.chart e₂).source ∩ (S.chart e₂) ⁻¹' Metric.ball 0 1
  have hD₁ : IsOpen D₁ := (S.chart e₁).isOpen_inter_preimage Metric.isOpen_ball
  have hD₂ : IsOpen D₂ := (S.chart e₂).isOpen_inter_preimage Metric.isOpen_ball
  have hdisj : ∀ x, x ∈ D₂ → x ∉ D₁ := by
    intro x hx2 hx1
    have h1 : x ∈ B.first.source := h₁ ▸ hx1.1
    have h2 : x ∈ B.second.source := h₂ ▸ hx2.1
    exact Set.disjoint_left.mp B.disjoint h1 h2
  have hcov : ∀ x, x ∉ D₁ → x ∉ D₂ → x ∈ (B.exterior : Set X) := by
    intro x hx1 hx2 hx
    rcases hx with hx | hx
    · exact hx1 (by rw [← h₁] at hx; exact deletedDisk_subset_unitDisk (h₁ ▸ B.first_disk) hx)
    · exact hx2 (by rw [← h₂] at hx; exact deletedDisk_subset_unitDisk (h₂ ▸ B.second_disk) hx)
  let g : S.ι → ℂ → ℂ := fun i z =>
    if (S.chart i).symm z ∈ D₁ then
      deriv (transition S.chart i e₁) z * f 0 (transition S.chart i e₁ z)
    else if (S.chart i).symm z ∈ D₂ then
      deriv (transition S.chart i e₂) z * f 1 (transition S.chart i e₂ z)
    else coefficient η i z
  have hg₁ : ∀ i z, (S.chart i).symm z ∈ D₁ →
      g i z = deriv (transition S.chart i e₁) z * f 0 (transition S.chart i e₁ z) := by
    intro i z h
    simp only [g, if_pos h]
  have hg₂ : ∀ i z, (S.chart i).symm z ∈ D₂ →
      g i z = deriv (transition S.chart i e₂) z * f 1 (transition S.chart i e₂ z) := by
    intro i z h
    simp only [g, if_neg (hdisj _ h), if_pos h]
  have hgU : ∀ i z, z ∈ (S.chart i).target → (S.chart i).symm z ∈ (B.exterior : Set X) →
      g i z = coefficient η i z := by
    intro i z hz hx
    by_cases h1 : (S.chart i).symm z ∈ D₁
    · rw [hg₁ i z h1, openAtlas_coefficient_transform B.exterior_nonempty η ⟨hz, h1.1⟩ hx]
      congr 1
      have hfx := hf₁ ⟨_, hx⟩ (h₁ ▸ h1.1) (by
        have := h1.2; rw [mem_preimage, mem_ball_zero_iff, h₁] at this; exact this)
      change f 0 ((S.chart e₁) ((S.chart i).symm z)) =
        coefficient η e₁ ((S.chart e₁) ((S.chart i).symm z))
      rw [h₁]
      exact hfx.symm
    by_cases h2 : (S.chart i).symm z ∈ D₂
    · rw [hg₂ i z h2, openAtlas_coefficient_transform B.exterior_nonempty η ⟨hz, h2.1⟩ hx]
      congr 1
      have hfx := hf₂ ⟨_, hx⟩ (h₂ ▸ h2.1) (by
        have := h2.2; rw [mem_preimage, mem_ball_zero_iff, h₂] at this; exact this)
      change f 1 ((S.chart e₂) ((S.chart i).symm z)) =
        coefficient η e₂ ((S.chart e₂) ((S.chart i).symm z))
      rw [h₂]
      exact hfx.symm
    · simp only [g, if_neg h1, if_neg h2]
  -- holomorphy
  have hholo : ∀ i, DifferentiableOn ℂ (g i) (S.chart i).target := by
    intro i z hz
    apply DifferentiableAt.differentiableWithinAt
    by_cases h1 : (S.chart i).symm z ∈ D₁
    · have hW : (S.chart i).target ∩ (S.chart i).symm ⁻¹' D₁ ∈ 𝓝 z :=
        ((S.chart i).isOpen_inter_preimage_symm hD₁).mem_nhds ⟨hz, h1⟩
      refine (pullback_differentiableAt (hf 0) ⟨hz, h1.1⟩ h1.2).congr_of_eventuallyEq ?_
      filter_upwards [hW] with w hw
      exact hg₁ i w hw.2
    by_cases h2 : (S.chart i).symm z ∈ D₂
    · have hW : (S.chart i).target ∩ (S.chart i).symm ⁻¹' D₂ ∈ 𝓝 z :=
        ((S.chart i).isOpen_inter_preimage_symm hD₂).mem_nhds ⟨hz, h2⟩
      refine (pullback_differentiableAt (hf 1) ⟨hz, h2.1⟩ h2.2).congr_of_eventuallyEq ?_
      filter_upwards [hW] with w hw
      exact hg₂ i w hw.2
    · have hx := hcov _ h1 h2
      have hW : (S.chart i).target ∩ (S.chart i).symm ⁻¹' (B.exterior : Set X) ∈ 𝓝 z :=
        ((S.chart i).isOpen_inter_preimage_symm B.exterior.2).mem_nhds ⟨hz, hx⟩
      have hT : ((openAtlas S B.exterior B.exterior_nonempty).chart i).target ∈ 𝓝 z :=
        ((openAtlas S B.exterior B.exterior_nonempty).chart i).open_target.mem_nhds
          ((mem_openAtlas_target B.exterior_nonempty).mpr ⟨hz, hx⟩)
      refine (((coefficient_holomorphic η i) z (mem_of_mem_nhds hT)).differentiableAt
        hT).congr_of_eventuallyEq ?_
      filter_upwards [hW] with w hw
      exact hgU i w hw.1 hw.2
  -- covector law
  have hcov' : ∀ i j z, z ∈ (transition S.chart i j).source →
      g i z = deriv (transition S.chart i j) z • g j (transition S.chart i j z) := by
    intro i j z hz
    have hzt : z ∈ (S.chart i).target := hz.1
    have hxj : (S.chart i).symm z ∈ (S.chart j).source := hz.2
    have hback : (S.chart j).symm (transition S.chart i j z) = (S.chart i).symm z :=
      (S.chart j).left_inv hxj
    have hT' : transition S.chart i j z ∈ (S.chart j).target := (S.chart j).map_source hxj
    rw [smul_eq_mul]
    by_cases h1 : (S.chart i).symm z ∈ D₁
    · have h1' : (S.chart j).symm (transition S.chart i j z) ∈ D₁ := hback ▸ h1
      rw [hg₁ i z h1, hg₁ j _ h1',
        transition_deriv_cocycle S.chart S.holo i j e₁ hz ⟨hzt, h1.1⟩]
      have hv : transition S.chart j e₁ (transition S.chart i j z) = transition S.chart i e₁ z := by
        change (S.chart e₁) ((S.chart j).symm (transition S.chart i j z)) =
          (S.chart e₁) ((S.chart i).symm z)
        rw [hback]
      rw [hv]
      ring
    by_cases h2 : (S.chart i).symm z ∈ D₂
    · have h2' : (S.chart j).symm (transition S.chart i j z) ∈ D₂ := hback ▸ h2
      rw [hg₂ i z h2, hg₂ j _ h2',
        transition_deriv_cocycle S.chart S.holo i j e₂ hz ⟨hzt, h2.1⟩]
      have hv : transition S.chart j e₂ (transition S.chart i j z) = transition S.chart i e₂ z := by
        change (S.chart e₂) ((S.chart j).symm (transition S.chart i j z)) =
          (S.chart e₂) ((S.chart i).symm z)
        rw [hback]
      rw [hv]
      ring
    · have hx := hcov _ h1 h2
      rw [hgU i z hzt hx, hgU j _ hT' (hback ▸ hx)]
      exact openAtlas_coefficient_transform B.exterior_nonempty η hz hx
  let η' : Differential S ℂ := ⟨g, hholo, hcov'⟩
  refine ⟨η', fun i z hz => ?_⟩
  obtain ⟨hzt, hx⟩ := (mem_openAtlas_target B.exterior_nonempty).mp hz
  exact (hgU i z hzt hx).symm

end ArithCoh.Jorgenson.Degeneration.LiftCompletion
