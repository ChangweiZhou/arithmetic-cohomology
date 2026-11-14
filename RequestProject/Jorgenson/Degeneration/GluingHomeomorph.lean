module

public import RequestProject.Jorgenson.Degeneration.GluingMap
public import Mathlib.Topology.Homeomorph.Defs

/-! # Uniqueness of the space obtained by open gluing

Any space with the same two open embeddings, cover and exact overlap is
homeomorphic to the constructed quotient. This transports the original
plumbing carrier to the nonzero fibers of the total smoothing projection.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.OpenGluing

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def coverMap (e : OpenPartialHomeomorph X Y) (l : X → Z) (r : Y → Z)
    (hrel : ∀ x y, l x = r y ↔ x ∈ e.source ∧ e x = y) : Space e → Z :=
  gluedMap e l r (fun x hx => (hrel x (e x)).mpr ⟨hx, rfl⟩)

theorem coverMap_injective (e : OpenPartialHomeomorph X Y) {l : X → Z} {r : Y → Z}
    (hl : Function.Injective l) (hr : Function.Injective r)
    (hrel : ∀ x y, l x = r y ↔ x ∈ e.source ∧ e x = y) :
    Function.Injective (coverMap e l r hrel) := by
  intro p q hpq
  rcases cover e p with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rcases cover e q with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · exact congrArg (left e) (hl hpq)
    · exact (left_eq_right e x y').mpr ((hrel x y').mp hpq)
  · rcases cover e q with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · exact ((left_eq_right e x' y).mpr ((hrel x' y).mp hpq.symm)).symm
    · exact congrArg (right e) (hr hpq)

theorem coverMap_surjective (e : OpenPartialHomeomorph X Y) (l : X → Z) (r : Y → Z)
    (hrel : ∀ x y, l x = r y ↔ x ∈ e.source ∧ e x = y)
    (hc : ∀ p, (∃ x, l x = p) ∨ ∃ y, r y = p) :
    Function.Surjective (coverMap e l r hrel) := by
  intro p
  rcases hc p with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact ⟨left e x, rfl⟩
  · exact ⟨right e y, rfl⟩

theorem coverMap_isOpenMap (e : OpenPartialHomeomorph X Y) {l : X → Z} {r : Y → Z}
    (hl : IsOpenMap l) (hr : IsOpenMap r)
    (hrel : ∀ x y, l x = r y ↔ x ∈ e.source ∧ e x = y) :
    IsOpenMap (coverMap e l r hrel) := by
  intro U hU
  have heq : coverMap e l r hrel '' U = l '' (left e ⁻¹' U) ∪ r '' (right e ⁻¹' U) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      rcases cover e q with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨x, hq, rfl⟩
      · exact Or.inr ⟨y, hq, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨left e x, hx, rfl⟩
      · exact ⟨right e y, hy, rfl⟩
  rw [heq]
  exact (hl _ (hU.preimage (left_continuous e))).union (hr _ (hU.preimage (right_continuous e)))

/-- The actual quotient is characterized up to homeomorphism by its open
pieces and their exact overlap relation. -/
def homeomorphOfCover (e : OpenPartialHomeomorph X Y) {l : X → Z} {r : Y → Z}
    (hl : IsOpenEmbedding l) (hr : IsOpenEmbedding r)
    (hrel : ∀ x y, l x = r y ↔ x ∈ e.source ∧ e x = y)
    (hc : ∀ p, (∃ x, l x = p) ∨ ∃ y, r y = p) : Space e ≃ₜ Z :=
  (Equiv.ofBijective (coverMap e l r hrel)
    ⟨coverMap_injective e hl.injective hr.injective hrel, coverMap_surjective e l r hrel hc⟩).toHomeomorphOfContinuousOpen
      (gluedMap_continuous e l r (fun x hx => (hrel x (e x)).mpr ⟨hx, rfl⟩)
        hl.continuous hr.continuous)
      (coverMap_isOpenMap e hl.isOpenMap hr.isOpenMap hrel)

end ArithCoh.Jorgenson.Degeneration.OpenGluing
