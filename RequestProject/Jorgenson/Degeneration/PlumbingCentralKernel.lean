module

public import RequestProject.Jorgenson.Degeneration.PlumbingCentralIdentifications

/-! # The central fiber identifies precisely the two marked points

The equality kernel of the actual continuous normalization map is proved
explicitly. In particular no other points of the fixed base are collapsed.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem normalization_point_cover (B : BaseCharts X) (x : X) :
    x ∈ B.exterior ∨ x ∈ coordinateDisk B.first ∨ x ∈ coordinateDisk B.second := by
  have h : x ∈ ((B.exterior : Set X) ∪ coordinateDisk B.first) ∪ coordinateDisk B.second := by
    rw [normalization_disk_cover]
    exact mem_univ _
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem centralNormalization_eq_iff (B : BaseCharts X) (x y : X) :
    centralNormalization B x = centralNormalization B y ↔
      x = y ∨ (x = B.firstMarkedPoint ∧ y = B.secondMarkedPoint) ∨
        (x = B.secondMarkedPoint ∧ y = B.firstMarkedPoint) := by
  constructor
  · intro h
    rcases normalization_point_cover B x with hx | hx | hx <;>
      rcases normalization_point_cover B y with hy | hy | hy
    · let x' : B.exterior := ⟨x, hx⟩
      let y' : B.exterior := ⟨y, hy⟩
      have h' : exteriorTotalFiberInclusion B nodeZero x' = exteriorTotalFiberInclusion B nodeZero y' := by
        calc
          exteriorTotalFiberInclusion B nodeZero x' = centralNormalization B x := (centralNormalization_exterior B x').symm
          _ = centralNormalization B y := h
          _ = exteriorTotalFiberInclusion B nodeZero y' := centralNormalization_exterior B y'
      exact Or.inl (congrArg Subtype.val (((exteriorTotalFiber_openEmbedding B nodeZero).injective) h'))
    · let x' : B.exterior := ⟨x, hx⟩
      let y' : coordinateDisk B.first := ⟨y, hy⟩
      have h' : exteriorTotalFiberInclusion B nodeZero x' = centralFirstInclusion B y' := by
        calc
          exteriorTotalFiberInclusion B nodeZero x' = centralNormalization B x := (centralNormalization_exterior B x').symm
          _ = centralNormalization B y := h
          _ = centralFirstInclusion B y' := centralNormalization_first B y'
      exact Or.inl ((central_exterior_first_eq_iff B x' y').mp h')
    · let x' : B.exterior := ⟨x, hx⟩
      let y' : coordinateDisk B.second := ⟨y, hy⟩
      have h' : exteriorTotalFiberInclusion B nodeZero x' = centralSecondInclusion B y' := by
        calc
          exteriorTotalFiberInclusion B nodeZero x' = centralNormalization B x := (centralNormalization_exterior B x').symm
          _ = centralNormalization B y := h
          _ = centralSecondInclusion B y' := centralNormalization_second B y'
      exact Or.inl ((central_exterior_second_eq_iff B x' y').mp h')
    · let x' : coordinateDisk B.first := ⟨x, hx⟩
      let y' : B.exterior := ⟨y, hy⟩
      have h' : centralFirstInclusion B x' = exteriorTotalFiberInclusion B nodeZero y' := by
        calc
          centralFirstInclusion B x' = centralNormalization B x := (centralNormalization_first B x').symm
          _ = centralNormalization B y := h
          _ = exteriorTotalFiberInclusion B nodeZero y' := centralNormalization_exterior B y'
      exact Or.inl (((central_exterior_first_eq_iff B y' x').mp h'.symm).symm)
    · let x' : coordinateDisk B.first := ⟨x, hx⟩
      let y' : coordinateDisk B.first := ⟨y, hy⟩
      have h' : centralFirstInclusion B x' = centralFirstInclusion B y' := by
        calc
          centralFirstInclusion B x' = centralNormalization B x := (centralNormalization_first B x').symm
          _ = centralNormalization B y := h
          _ = centralFirstInclusion B y' := centralNormalization_first B y'
      exact Or.inl (congrArg Subtype.val ((centralFirstInclusion_injective B) h'))
    · let x' : coordinateDisk B.first := ⟨x, hx⟩
      let y' : coordinateDisk B.second := ⟨y, hy⟩
      have h' : centralFirstInclusion B x' = centralSecondInclusion B y' := by
        calc
          centralFirstInclusion B x' = centralNormalization B x := (centralNormalization_first B x').symm
          _ = centralNormalization B y := h
          _ = centralSecondInclusion B y' := centralNormalization_second B y'
      have hz := (central_first_second_eq_iff B x' y').mp h'
      exact Or.inr (Or.inl ⟨(first_coordinate_zero_iff B x').mp hz.1,
        (second_coordinate_zero_iff B y').mp hz.2⟩)
    · let x' : coordinateDisk B.second := ⟨x, hx⟩
      let y' : B.exterior := ⟨y, hy⟩
      have h' : centralSecondInclusion B x' = exteriorTotalFiberInclusion B nodeZero y' := by
        calc
          centralSecondInclusion B x' = centralNormalization B x := (centralNormalization_second B x').symm
          _ = centralNormalization B y := h
          _ = exteriorTotalFiberInclusion B nodeZero y' := centralNormalization_exterior B y'
      exact Or.inl (((central_exterior_second_eq_iff B y' x').mp h'.symm).symm)
    · let x' : coordinateDisk B.second := ⟨x, hx⟩
      let y' : coordinateDisk B.first := ⟨y, hy⟩
      have h' : centralSecondInclusion B x' = centralFirstInclusion B y' := by
        calc
          centralSecondInclusion B x' = centralNormalization B x := (centralNormalization_second B x').symm
          _ = centralNormalization B y := h
          _ = centralFirstInclusion B y' := centralNormalization_first B y'
      have hz := (central_first_second_eq_iff B y' x').mp h'.symm
      exact Or.inr (Or.inr ⟨(second_coordinate_zero_iff B x').mp hz.2,
        (first_coordinate_zero_iff B y').mp hz.1⟩)
    · let x' : coordinateDisk B.second := ⟨x, hx⟩
      let y' : coordinateDisk B.second := ⟨y, hy⟩
      have h' : centralSecondInclusion B x' = centralSecondInclusion B y' := by
        calc
          centralSecondInclusion B x' = centralNormalization B x := (centralNormalization_second B x').symm
          _ = centralNormalization B y := h
          _ = centralSecondInclusion B y' := centralNormalization_second B y'
      exact Or.inl (congrArg Subtype.val ((centralSecondInclusion_injective B) h'))
  · rintro (rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩)
    · rfl
    · rw [hx, hy, centralNormalization_firstMarkedPoint, centralNormalization_secondMarkedPoint]
    · rw [hx, hy, centralNormalization_firstMarkedPoint, centralNormalization_secondMarkedPoint]

omit [T2Space X] in
theorem markedPoints_distinct (B : BaseCharts X) : B.firstMarkedPoint ≠ B.secondMarkedPoint := by
  have h1 : B.firstMarkedPoint ∈ B.first.source := B.first.map_target
    (B.first_disk (by norm_num [Metric.mem_closedBall]))
  have h2 : B.secondMarkedPoint ∈ B.second.source := B.second.map_target
    (B.second_disk (by norm_num [Metric.mem_closedBall]))
  intro h
  rw [h] at h1
  exact Set.disjoint_left.mp B.disjoint h1 h2

theorem centralNormalization_eq_node_iff (B : BaseCharts X) (x : X) :
    centralNormalization B x = centralNodeFiber B ↔ x = B.firstMarkedPoint ∨ x = B.secondMarkedPoint := by
  rw [← centralNormalization_firstMarkedPoint B, centralNormalization_eq_iff]
  constructor
  · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h, rfl⟩)

end ArithCoh.Jorgenson.Degeneration.Plumbing
