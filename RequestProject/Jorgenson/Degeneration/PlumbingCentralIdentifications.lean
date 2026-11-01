module

public import RequestProject.Jorgenson.Degeneration.PlumbingCentralSurjection

/-! # Exact point identifications in the global central fiber -/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X]

def BaseCharts.firstMarkedPoint (B : BaseCharts X) : X := B.first.symm 0

def BaseCharts.secondMarkedPoint (B : BaseCharts X) : X := B.second.symm 0

def centralNodeFiber (B : BaseCharts X) : TotalFiber B nodeZero :=
  ⟨centralNode B, centralNode_projection B⟩

omit [T2Space X] in
theorem diskCoordinate_injective (e : OpenPartialHomeomorph X ℂ) : Function.Injective (diskCoordinate e) := by
  intro x y h
  apply Subtype.ext
  exact e.injOn x.property.1 y.property.1 (congrArg Subtype.val h)

theorem centralFirstInclusion_injective (B : BaseCharts X) : Function.Injective (centralFirstInclusion B) := by
  intro x y h
  apply diskCoordinate_injective B.first
  apply Subtype.ext
  exact congrArg (fun p : NodeFiber nodeZero => p.val.val.1)
    ((nodeTotalFiber_openEmbedding B nodeZero).injective h)

theorem centralSecondInclusion_injective (B : BaseCharts X) : Function.Injective (centralSecondInclusion B) := by
  intro x y h
  apply diskCoordinate_injective B.second
  apply Subtype.ext
  exact congrArg (fun p : NodeFiber nodeZero => p.val.val.2)
    ((nodeTotalFiber_openEmbedding B nodeZero).injective h)

theorem central_first_second_eq_iff (B : BaseCharts X)
    (x : coordinateDisk B.first) (y : coordinateDisk B.second) :
    centralFirstInclusion B x = centralSecondInclusion B y ↔ B.first x = 0 ∧ B.second y = 0 := by
  constructor
  · intro h
    have hp : (B.first x, (0 : ℂ)) = (0, B.second y) :=
      congrArg (fun p : NodeFiber nodeZero => p.val.val)
        ((nodeTotalFiber_openEmbedding B nodeZero).injective h)
    exact ⟨congrArg Prod.fst hp, (congrArg Prod.snd hp).symm⟩
  · rintro ⟨hx, hy⟩
    apply congrArg (nodeTotalFiberInclusion B nodeZero)
    apply Subtype.ext
    apply Subtype.ext
    change (B.first x, (0 : ℂ)) = (0, B.second y)
    rw [hx, hy]

theorem central_exterior_first_eq_iff (B : BaseCharts X) (x : B.exterior) (y : coordinateDisk B.first) :
    exteriorTotalFiberInclusion B nodeZero x = centralFirstInclusion B y ↔ (x : X) = (y : X) := by
  constructor
  · intro h
    have he : OpenGluing.left (totalOverlap B) (x, nodeZero) =
        OpenGluing.right (totalOverlap B) (centralLeftNode (diskCoordinate B.first y)).val :=
      congrArg Subtype.val h
    have hg := (totalOverlap_graph B _ _).mp ((OpenGluing.left_eq_right _ _ _).mp he)
    rcases hg with hg | hg
    · have hx : (x : X) = B.first.symm (B.first y) := hg.1
      exact hx.trans (B.first.left_inv y.property.1)
    · have hx : (x : X) = B.second.symm 0 := hg.1
      exact False.elim (x.property (Or.inr ⟨0,
        by norm_num [Metric.mem_closedBall, dist_zero_right], hx.symm⟩))
  · intro h
    have hy : (y : X) ∈ B.exterior := h ▸ x.property
    have hxy : x = ⟨y, hy⟩ := Subtype.ext h
    rw [hxy]
    exact centralExterior_first B y hy

theorem central_exterior_second_eq_iff (B : BaseCharts X) (x : B.exterior) (y : coordinateDisk B.second) :
    exteriorTotalFiberInclusion B nodeZero x = centralSecondInclusion B y ↔ (x : X) = (y : X) := by
  constructor
  · intro h
    have he : OpenGluing.left (totalOverlap B) (x, nodeZero) =
        OpenGluing.right (totalOverlap B) (centralRightNode (diskCoordinate B.second y)).val :=
      congrArg Subtype.val h
    have hg := (totalOverlap_graph B _ _).mp ((OpenGluing.left_eq_right _ _ _).mp he)
    rcases hg with hg | hg
    · have hx : (x : X) = B.first.symm 0 := hg.1
      exact False.elim (x.property (Or.inl ⟨0,
        by norm_num [Metric.mem_closedBall, dist_zero_right], hx.symm⟩))
    · have hx : (x : X) = B.second.symm (B.second y) := hg.1
      exact hx.trans (B.second.left_inv y.property.1)
  · intro h
    have hy : (y : X) ∈ B.exterior := h ▸ x.property
    have hxy : x = ⟨y, hy⟩ := Subtype.ext h
    rw [hxy]
    exact centralExterior_second B y hy

omit [T2Space X] in
theorem first_coordinate_zero_iff (B : BaseCharts X) (x : coordinateDisk B.first) :
    B.first x = 0 ↔ (x : X) = B.firstMarkedPoint := by
  constructor
  · intro h
    rw [BaseCharts.firstMarkedPoint, ← h, B.first.left_inv x.property.1]
  · intro h
    have ht : (0 : ℂ) ∈ B.first.target := B.first_disk (by norm_num [Metric.mem_closedBall])
    rw [h, BaseCharts.firstMarkedPoint, B.first.right_inv ht]

theorem centralNormalization_firstMarkedPoint (B : BaseCharts X) :
    centralNormalization B B.firstMarkedPoint = centralNodeFiber B := by
  let x := inverseDiskPoint B.first B.first_disk 0 (by norm_num)
  change centralNormalization B (x : X) = _
  rw [centralNormalization_first B x]
  apply Subtype.ext
  apply congrArg (totalNeckInclusion B)
  apply Subtype.ext
  change (B.first x, (0 : ℂ)) = (0, 0)
  rw [inverseDiskPoint_coordinate B.first B.first_disk 0]

omit [T2Space X] in
theorem second_coordinate_zero_iff (B : BaseCharts X) (x : coordinateDisk B.second) :
    B.second x = 0 ↔ (x : X) = B.secondMarkedPoint := by
  constructor
  · intro h
    rw [BaseCharts.secondMarkedPoint, ← h, B.second.left_inv x.property.1]
  · intro h
    have ht : (0 : ℂ) ∈ B.second.target := B.second_disk (by norm_num [Metric.mem_closedBall])
    rw [h, BaseCharts.secondMarkedPoint, B.second.right_inv ht]

theorem centralNormalization_secondMarkedPoint (B : BaseCharts X) :
    centralNormalization B B.secondMarkedPoint = centralNodeFiber B := by
  let x := inverseDiskPoint B.second B.second_disk 0 (by norm_num)
  change centralNormalization B (x : X) = _
  rw [centralNormalization_second B x]
  apply Subtype.ext
  apply congrArg (totalNeckInclusion B)
  apply Subtype.ext
  change ((0 : ℂ), B.second x) = (0, 0)
  rw [inverseDiskPoint_coordinate B.second B.second_disk 0]

end ArithCoh.Jorgenson.Degeneration.Plumbing
