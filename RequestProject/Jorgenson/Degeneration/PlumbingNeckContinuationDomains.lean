module

public import RequestProject.Jorgenson.Degeneration.PlumbingArbitraryFormOverlap
public import RequestProject.Jorgenson.Degeneration.ComplexAnnulusGeometry

/-! # Actual exterior chart neighborhoods of the neck boundary circles

The marked exterior targets cover the outer circle and, after inversion, the
inner circle. Together with the neck they contain its entire closed annulus.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface Conformal Differentials

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]

theorem BaseCharts.second_outer_mem_exterior (B : BaseCharts X) {x : X}
    (hx : x ∈ B.second.source) (hr : (1 / 4 : ℝ) < ‖B.second x‖) : x ∈ B.exterior := by
  rintro (h | h)
  · exact Set.disjoint_left.mp B.disjoint
      (deletedDisk_subset_source B.first B.first_disk h) hx
  · rcases h with ⟨z, hz, heq⟩
    have hnorm : ‖z‖ ≤ (1 / 4 : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    rw [← heq, B.second.right_inv (quarter_disk_subset B.second_disk hz)] at hr
    linarith

def exteriorCoordinateTarget (B : BaseCharts X) (S : FiniteHolAtlas X) (e : S.ι) : Set ℂ :=
  ((S.chart e).subtypeRestr B.exterior_nonempty).target

theorem exteriorCoordinateTarget_isOpen (B : BaseCharts X) (S : FiniteHolAtlas X) (e : S.ι) :
    IsOpen (exteriorCoordinateTarget B S e) :=
  ((S.chart e).subtypeRestr B.exterior_nonempty).open_target

theorem first_exteriorCoordinateTarget (B : BaseCharts X) (S : FiniteHolAtlas X)
    (e : S.ι) (he : S.chart e = B.first) {z : ℂ}
    (hz : z ∈ B.first.target) (hlo : (1 / 4 : ℝ) < ‖z‖) :
    z ∈ exteriorCoordinateTarget B S e := by
  have hx : B.first.symm z ∈ B.exterior :=
    B.first_outer_mem_exterior (B.first.map_target hz) (by rwa [B.first.right_inv hz])
  let x : B.exterior := ⟨B.first.symm z, hx⟩
  have hs : (x : X) ∈ (S.chart e).source := by rw [he]; exact B.first.map_target hz
  have hm := (S.chart e).map_subtype_source B.exterior_nonempty hs
  change S.chart e (B.first.symm z) ∈ exteriorCoordinateTarget B S e at hm
  simpa only [he, B.first.right_inv hz] using hm

theorem second_exteriorCoordinateTarget (B : BaseCharts X) (S : FiniteHolAtlas X)
    (e : S.ι) (he : S.chart e = B.second) {z : ℂ}
    (hz : z ∈ B.second.target) (hlo : (1 / 4 : ℝ) < ‖z‖) :
    z ∈ exteriorCoordinateTarget B S e := by
  have hx : B.second.symm z ∈ B.exterior :=
    B.second_outer_mem_exterior (B.second.map_target hz) (by rwa [B.second.right_inv hz])
  let x : B.exterior := ⟨B.second.symm z, hx⟩
  have hs : (x : X) ∈ (S.chart e).source := by rw [he]; exact B.second.map_target hz
  have hm := (S.chart e).map_subtype_source B.exterior_nonempty hs
  change S.chart e (B.second.symm z) ∈ exteriorCoordinateTarget B S e at hm
  simpa only [he, B.second.right_inv hz] using hm

def reflectedCoordinateDomain (τ : Parameter) (V : Set ℂ) : Set ℂ :=
  τ.swap.source ∩ τ.swap ⁻¹' V

theorem reflectedCoordinateDomain_isOpen (τ : Parameter) {V : Set ℂ} (hV : IsOpen V) :
    IsOpen (reflectedCoordinateDomain τ V) := τ.swap.isOpen_inter_preimage hV

theorem closed_neck_coordinate_cover (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second) :
    ComplexAnnulus.closedAnnulus ‖τ.value‖ 1 ⊆
      ((τ.neck : Set ℂ) ∪ exteriorCoordinateTarget B S e₁) ∪
        reflectedCoordinateDomain τ (exteriorCoordinateTarget B S e₂) := by
  intro z hz
  obtain ⟨hlo, hhi⟩ := ComplexAnnulus.mem_closedAnnulus.mp hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt ((norm_pos_iff.mpr τ.nonzero).trans_le hlo))
  by_cases hn : z ∈ τ.neck
  · exact Or.inl (Or.inl hn)
  · by_cases heq : ‖z‖ = 1
    · apply Or.inl ∘ Or.inr
      apply first_exteriorCoordinateTarget B S e₁ he₁
      · apply B.first_disk
        simpa only [Metric.mem_closedBall, dist_zero_right] using hhi
      · rw [heq]; norm_num
    · have hzi : ‖z‖ = ‖τ.value‖ := by
        have hnhi : ‖z‖ < 1 := lt_of_le_of_ne hhi heq
        by_contra hne
        exact hn ⟨lt_of_le_of_ne hlo (Ne.symm hne), hnhi⟩
      apply Or.inr
      refine ⟨hz0, ?_⟩
      change τ.value / z ∈ exteriorCoordinateTarget B S e₂
      have hw : ‖τ.value / z‖ = 1 := by
        rw [norm_div, hzi, div_self (norm_ne_zero_iff.mpr τ.nonzero)]
      apply second_exteriorCoordinateTarget B S e₂ he₂
      · apply B.second_disk
        simpa only [Metric.mem_closedBall, dist_zero_right, hw] using (le_refl (1 : ℝ))
      · rw [hw]; norm_num

theorem first_exteriorCoordinateTarget_norm (B : BaseCharts X) (S : FiniteHolAtlas X)
    (e : S.ι) (he : S.chart e = B.first) {z : ℂ}
    (hz : z ∈ exteriorCoordinateTarget B S e) : (1 / 4 : ℝ) < ‖z‖ := by
  let C := (S.chart e).subtypeRestr B.exterior_nonempty
  let x : B.exterior := C.symm z
  have hs : (x : X) ∈ B.first.source := by
    have h := C.map_target hz
    rw [OpenPartialHomeomorph.subtypeRestr_source] at h
    rwa [he] at h
  have hv : B.first x = z := by rw [← he]; exact C.right_inv hz
  have h := B.exterior_norm_first x hs
  rwa [hv] at h

theorem second_exteriorCoordinateTarget_norm (B : BaseCharts X) (S : FiniteHolAtlas X)
    (e : S.ι) (he : S.chart e = B.second) {z : ℂ}
    (hz : z ∈ exteriorCoordinateTarget B S e) : (1 / 4 : ℝ) < ‖z‖ := by
  let C := (S.chart e).subtypeRestr B.exterior_nonempty
  let x : B.exterior := C.symm z
  have hs : (x : X) ∈ B.second.source := by
    have h := C.map_target hz
    rw [OpenPartialHomeomorph.subtypeRestr_source] at h
    rwa [he] at h
  have hv : B.second x = z := by rw [← he]; exact C.right_inv hz
  have h := B.exterior_norm_second x hs
  rwa [hv] at h

theorem exteriorCoordinateDomains_disjoint (B : BaseCharts X) (τ : Parameter)
    (S : FiniteHolAtlas X) (e₁ e₂ : S.ι)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second) :
    Disjoint (exteriorCoordinateTarget B S e₁)
      (reflectedCoordinateDomain τ (exteriorCoordinateTarget B S e₂)) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  have h₁ := first_exteriorCoordinateTarget_norm B S e₁ he₁ hz
  have h₂ := second_exteriorCoordinateTarget_norm B S e₂ he₂ hw.2
  change (1 / 4 : ℝ) < ‖τ.value / z‖ at h₂
  rw [norm_div] at h₂
  have hp : 0 < ‖z‖ := lt_trans (by norm_num : (0 : ℝ) < 1 / 4) h₁
  have hmul := (lt_div_iff₀ hp).mp h₂
  nlinarith [τ.small]

end ArithCoh.Jorgenson.Degeneration.Plumbing
