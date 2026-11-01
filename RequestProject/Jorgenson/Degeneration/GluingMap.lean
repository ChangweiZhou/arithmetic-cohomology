module

public import RequestProject.Jorgenson.Degeneration.PlumbingGluing

/-! # Maps out of the actual open-gluing quotient

Compatible continuous maps on the two pieces descend to a unique continuous
map on the quotient. The overlap compatibility is the actual identification
used in `OpenGluing.Space`.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.OpenGluing

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

omit [TopologicalSpace Z] in
theorem map_respects (e : OpenPartialHomeomorph X Y) (f : X → Z) (g : Y → Z)
    (hfg : ∀ x ∈ e.source, f x = g (e x)) :
    ∀ a b, (setoid e).r a b → Sum.elim f g a = Sum.elim f g b := by
  intro a b h
  cases a with
  | inl x =>
    cases b with
    | inl x' => exact congrArg f h
    | inr y => exact (hfg x h.1).trans (congrArg g h.2)
  | inr y =>
    cases b with
    | inl x => exact ((hfg x h.1).trans (congrArg g h.2)).symm
    | inr y' => exact congrArg g h

def gluedMap (e : OpenPartialHomeomorph X Y) (f : X → Z) (g : Y → Z)
    (hfg : ∀ x ∈ e.source, f x = g (e x)) : Space e → Z :=
  Quotient.lift (Sum.elim f g) (map_respects e f g hfg)

theorem gluedMap_left (e : OpenPartialHomeomorph X Y) (f : X → Z) (g : Y → Z)
    (hfg : ∀ x ∈ e.source, f x = g (e x)) (x : X) :
    gluedMap e f g hfg (left e x) = f x := rfl

theorem gluedMap_right (e : OpenPartialHomeomorph X Y) (f : X → Z) (g : Y → Z)
    (hfg : ∀ x ∈ e.source, f x = g (e x)) (y : Y) :
    gluedMap e f g hfg (right e y) = g y := rfl

theorem gluedMap_continuous (e : OpenPartialHomeomorph X Y) (f : X → Z) (g : Y → Z)
    (hfg : ∀ x ∈ e.source, f x = g (e x)) (hf : Continuous f) (hg : Continuous g) :
    Continuous (gluedMap e f g hfg) :=
  (hf.sumElim hg).quotient_lift _

theorem gluedMap_unique (e : OpenPartialHomeomorph X Y) (f : X → Z) (g : Y → Z)
    (hfg : ∀ x ∈ e.source, f x = g (e x)) (k : Space e → Z)
    (hl : ∀ x, k (left e x) = f x) (hr : ∀ y, k (right e y) = g y) :
    k = gluedMap e f g hfg := by
  funext p
  rcases cover e p with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact hl x
  · exact hr y

end ArithCoh.Jorgenson.Degeneration.OpenGluing
