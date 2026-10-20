import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Category.Cat

/-!
# The source's isomorphism classes of category equivalences

IUT I §0 pp33,35 defines an isomorphism of categories as a NATURAL-ISO
CLASS of equivalences, and uses ALL such classes. This is the literal
coarsification of the2-category, not a chosen equivalence, field automorphism,
or finite permutation substitute. It is used below on actual connected
Galois/tempered-cover categories. No arithmetic reconstruction is assumed.
-/
noncomputable section
universe u v
namespace Iut.SourceFaithful.SourceCategoryIsomorphismClasses
open CategoryTheory CategoryTheory.Functor CategoryTheory.NatIso

variable (C D : Type u) [Category.{v} C] [Category.{v} D]

/-- Exactly the source relation: naturally isomorphic forward equivalences. -/
def equivalenceSetoid : Setoid (C ≌ D) where
  r e f := Nonempty (e.functor ≅ f.functor)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩,
    fun ⟨h⟩ => ⟨h.symm⟩, fun ⟨h⟩ ⟨k⟩ => ⟨h.trans k⟩⟩

/-- An actual source category isomorphism class (IUT I §0p33). -/
abbrev IsoClass := Quotient (equivalenceSetoid C D)

/-- Retain an equivalence only up to its original full natural-isomorphism ambiguity. -/
def ofEquivalence (e : C ≌ D) : IsoClass C D := Quotient.mk _ e

variable {C D}
@[simp] theorem ofEquivalence_eq_iff (e f : C ≌ D) :
    ofEquivalence C D e = ofEquivalence C D f ↔ Nonempty (e.functor ≅ f.functor) :=
  Quotient.eq

variable {E F : Type u} [Category.{v} E] [Category.{v} F]

/-- Naturality, not equality of representatives, makes composition well defined. -/
def compose (e : IsoClass C D) (f : IsoClass D E) : IsoClass C E :=
  Quotient.map₂ (fun e f => e.trans f) (by
    intro e e' he f f' hf
    obtain ⟨he⟩ := he
    obtain ⟨hf⟩ := hf
    exact ⟨isoWhiskerRight he f.functor ≪≫ isoWhiskerLeft e'.functor hf⟩) e f

@[simp] theorem compose_ofEquivalence (e : C ≌ D) (f : D ≌ E) :
    compose (ofEquivalence C D e) (ofEquivalence D E f) =
      ofEquivalence C E (e.trans f) := rfl

/-- Identity is the class of the identity equivalence. -/
def identity (C : Type u) [Category.{v} C] : IsoClass C C := ofEquivalence C C (CategoryTheory.Equivalence.refl (C := C))

@[simp] theorem identity_compose (e : IsoClass C D) : compose (identity C) e = e := by
  induction e using Quotient.inductionOn with
  | h e => exact Quotient.sound ⟨e.functor.leftUnitor⟩

@[simp] theorem compose_identity (e : IsoClass C D) : compose e (identity D) = e := by
  induction e using Quotient.inductionOn with
  | h e => exact Quotient.sound ⟨e.functor.rightUnitor⟩

theorem compose_assoc (e : IsoClass C D) (f : IsoClass D E) (g : IsoClass E F) :
    compose (compose e f) g = compose e (compose f g) := by
  induction e using Quotient.inductionOn with
  | h e =>
    induction f using Quotient.inductionOn with
    | h f =>
      induction g using Quotient.inductionOn with
      | h g => exact Quotient.sound ⟨Functor.associator e.functor f.functor g.functor⟩

/-- Forward natural-isomorphism ambiguity induces the genuine inverse ambiguity. -/
def inverseNatIso {e f : C ≌ D} (h : e.functor ≅ f.functor) : e.inverse ≅ f.inverse :=
  e.inverse.rightUnitor.symm ≪≫ isoWhiskerLeft e.inverse f.unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (isoWhiskerLeft e.inverse h.symm) f.inverse ≪≫
    isoWhiskerRight e.counitIso f.inverse ≪≫ f.inverse.leftUnitor

/-- The inverse CLASS is independent of a chosen equivalence representative. -/
def inverse (e : IsoClass C D) : IsoClass D C :=
  Quotient.map (fun e : C ≌ D => e.symm) (by
    intro e f h
    obtain ⟨h⟩ := h
    exact ⟨inverseNatIso h⟩) e

@[simp] theorem inverse_compose (e : IsoClass C D) : compose (inverse e) e = identity D := by
  induction e using Quotient.inductionOn with
  | h e => exact Quotient.sound ⟨e.counitIso⟩

@[simp] theorem compose_inverse (e : IsoClass C D) : compose e (inverse e) = identity C := by
  induction e using Quotient.inductionOn with
  | h e => exact Quotient.sound ⟨e.unitIso.symm⟩

/-- A source category object; distinct from Mathlib Cat with strict functor morphisms. -/
structure Object where
  category : Cat.{v,u}

/-- Exact coarsified isomorphism groupoid on categories in one source universe. -/
instance objectGroupoid : Groupoid (Object.{u,v}) where
  Hom C D := IsoClass C.category D.category
  id C := identity C.category
  comp := compose
  id_comp := identity_compose
  comp_id := compose_identity
  assoc := compose_assoc
  inv := inverse
  inv_comp := inverse_compose
  comp_inv := compose_inverse

end Iut.SourceFaithful.SourceCategoryIsomorphismClasses

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.SourceCategoryIsomorphismClasses.equivalenceSetoid
#print axioms Iut.SourceFaithful.SourceCategoryIsomorphismClasses.IsoClass
#print axioms Iut.SourceFaithful.SourceCategoryIsomorphismClasses.ofEquivalence
#print axioms Iut.SourceFaithful.SourceCategoryIsomorphismClasses.ofEquivalence_eq_iff
#print axioms Iut.SourceFaithful.SourceCategoryIsomorphismClasses.compose
#print axioms Iut.SourceFaithful.SourceCategoryIsomorphismClasses.compose_ofEquivalence
#print axioms Iut.SourceFaithful.SourceCategoryIsomorphismClasses.identity
#print axioms Iut.SourceFaithful.SourceCategoryIsomorphismClasses.identity_compose
#print axioms Iut.SourceFaithful.SourceCategoryIsomorphismClasses.compose_identity
#print axioms Iut.SourceFaithful.SourceCategoryIsomorphismClasses.compose_assoc
#print axioms Iut.SourceFaithful.SourceCategoryIsomorphismClasses.inverseNatIso
#print axioms Iut.SourceFaithful.SourceCategoryIsomorphismClasses.inverse
#print axioms Iut.SourceFaithful.SourceCategoryIsomorphismClasses.inverse_compose
#print axioms Iut.SourceFaithful.SourceCategoryIsomorphismClasses.compose_inverse
#print axioms Iut.SourceFaithful.SourceCategoryIsomorphismClasses.Object
#print axioms Iut.SourceFaithful.SourceCategoryIsomorphismClasses.objectGroupoid
