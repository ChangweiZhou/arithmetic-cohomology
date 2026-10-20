import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Groupoid
import SourcePolymorphisms

/-!
# IUT I's convention for isomorphisms between categories

Source: IUT I, Section 0, "Monoids and Categories", p.33. An isomorphism
between categories means a natural-isomorphism class of equivalences of
categories, not a strict isomorphism of the categories' object collections.

This file applies that definition to actual Mathlib categories, equivalences,
and natural isomorphisms. The chosen inverse, unit, and counit of an
equivalence are not retained as extra data in its class. Composition and
inversion descend to classes. Associativity and the unit/inverse laws become
equalities of classes because functor associators, unitors, and equivalence
units/counits are natural isomorphisms.

We also form the groupoid whose objects are actual categories in fixed
universes and whose morphisms are precisely these classes, and instantiate
the source's full poly-isomorphism convention in that groupoid.

Scope: this is the category-isomorphism part of the source's foundational
convention. It does not construct the noninvertible morphisms of the
coarsified 2-category, prime-strips, descent data, or any arithmetic comparison.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace Iut.SourceFaithful.SourceCategoryIsomorphisms

open CategoryTheory CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]
variable {F : Type u₄} [Category.{v₄} F]

/-- The source's natural-isomorphism relation on equivalences. -/
def Equivalent (e f : C ≌ D) : Prop := Nonempty (e.functor ≅ f.functor)

theorem equivalent_refl (e : C ≌ D) : Equivalent e e := ⟨Iso.refl _⟩

theorem equivalent_symm {e f : C ≌ D} (h : Equivalent e f) : Equivalent f e := by
  obtain ⟨α⟩ := h
  exact ⟨α.symm⟩

theorem equivalent_trans {e f g : C ≌ D} (h : Equivalent e f)
    (k : Equivalent f g) : Equivalent e g := by
  obtain ⟨α⟩ := h
  obtain ⟨β⟩ := k
  exact ⟨α ≪≫ β⟩

/-- Equivalences identified exactly when their forward functors are naturally isomorphic. -/
def equivalenceSetoid (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] : Setoid (C ≌ D) where
  r := Equivalent
  iseqv := ⟨equivalent_refl, equivalent_symm, equivalent_trans⟩

/-- An isomorphism between categories in the terminology of IUT I, Section 0. -/
def CategoryIso (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] := Quotient (equivalenceSetoid C D)

/-- The natural-isomorphism class of an actual equivalence. -/
def classOf (e : C ≌ D) : CategoryIso C D := Quotient.mk _ e

theorem classOf_eq_iff (e f : C ≌ D) :
    classOf e = classOf f ↔ Nonempty (e.functor ≅ f.functor) :=
  Quotient.eq

/-- Whiskering natural isomorphisms makes equivalence composition respect the relation. -/
theorem equivalent_comp {e e' : C ≌ D} {f f' : D ≌ E}
    (h : Equivalent e e') (k : Equivalent f f') :
    Equivalent (e.trans f) (e'.trans f') := by
  obtain ⟨α⟩ := h
  obtain ⟨β⟩ := k
  exact ⟨isoWhiskerRight α f.functor ≪≫ isoWhiskerLeft e'.functor β⟩

/-- Composition in source order: first `p`, then `q`. -/
def comp (p : CategoryIso C D) (q : CategoryIso D E) : CategoryIso C E :=
  Quotient.liftOn₂ p q (fun e f => classOf (e.trans f)) fun _ _ _ _ h k =>
    Quotient.sound (equivalent_comp h k)

@[simp] theorem comp_classOf (e : C ≌ D) (f : D ≌ E) :
    comp (classOf e) (classOf f) = classOf (e.trans f) := rfl

/-- Identity equivalence class. -/
def identity (C : Type u₁) [Category.{v₁} C] : CategoryIso C C :=
  classOf (CategoryTheory.Equivalence.refl (C := C))

/-- Inverse functors are naturally isomorphic whenever forward functors are. -/
theorem equivalent_inverse {e f : C ≌ D} (h : Equivalent e f) :
    Equivalent e.symm f.symm := by
  obtain ⟨α⟩ := h
  exact ⟨Iso.isoInverseOfIsoFunctor α⟩

/-- Inversion of equivalence classes; independent of the chosen representative. -/
def inverse (p : CategoryIso C D) : CategoryIso D C :=
  Quotient.liftOn p (fun e => classOf e.symm) fun _ _ h =>
    Quotient.sound (equivalent_inverse h)

@[simp] theorem inverse_classOf (e : C ≌ D) :
    inverse (classOf e) = classOf e.symm := rfl

theorem comp_assoc (p : CategoryIso C D) (q : CategoryIso D E)
    (r : CategoryIso E F) : comp (comp p q) r = comp p (comp q r) := by
  induction p using Quotient.inductionOn with
  | h e =>
    induction q using Quotient.inductionOn with
    | h f =>
      induction r using Quotient.inductionOn with
      | h g => exact Quotient.sound ⟨Functor.associator e.functor f.functor g.functor⟩

@[simp] theorem identity_comp (p : CategoryIso C D) : comp (identity C) p = p := by
  induction p using Quotient.inductionOn with
  | h e => exact Quotient.sound ⟨e.functor.leftUnitor⟩

@[simp] theorem comp_identity (p : CategoryIso C D) : comp p (identity D) = p := by
  induction p using Quotient.inductionOn with
  | h e => exact Quotient.sound ⟨e.functor.rightUnitor⟩

@[simp] theorem comp_inverse (p : CategoryIso C D) :
    comp p (inverse p) = identity C := by
  induction p using Quotient.inductionOn with
  | h e => exact Quotient.sound ⟨e.unitIso.symm⟩

@[simp] theorem inverse_comp (p : CategoryIso C D) :
    comp (inverse p) p = identity D := by
  induction p using Quotient.inductionOn with
  | h e => exact Quotient.sound ⟨e.counitIso⟩

@[simp] theorem inverse_inverse (p : CategoryIso C D) : inverse (inverse p) = p := by
  induction p using Quotient.inductionOn with
  | h e => exact Quotient.sound ⟨Iso.refl _⟩

@[simp] theorem inverse_identity (C : Type u₁) [Category.{v₁} C] :
    inverse (identity C) = identity C := Quotient.sound ⟨Iso.refl _⟩

theorem inverse_comp_eq (p : CategoryIso C D) (q : CategoryIso D E) :
    inverse (comp p q) = comp (inverse q) (inverse p) := by
  induction p using Quotient.inductionOn with
  | h e =>
    induction q using Quotient.inductionOn with
    | h f => exact Quotient.sound ⟨Iso.refl _⟩

/-- Different choices of inverse/unit/counit cannot distinguish classes with the same
forward functor. This is a special case of natural-isomorphism invariance. -/
theorem classOf_eq_of_functor_eq {e f : C ≌ D} (h : e.functor = f.functor) :
    classOf e = classOf f := by
  apply (classOf_eq_iff e f).2
  exact ⟨Eq.ndrec (motive := fun H => e.functor ≅ H) (Iso.refl e.functor) h⟩

/-- Any equivalence package with naturally isomorphic forward functor gives the same class. -/
theorem classOf_eq_of_natIso {e f : C ≌ D} (α : e.functor ≅ f.functor) :
    classOf e = classOf f := Quotient.sound ⟨α⟩

set_option linter.checkUnivs false in
/-- An actual category, bundled only to give the coarsified groupoid an object type. -/
structure CategoryObject where
  carrier : Type u₁
  category : Category.{v₁} carrier

attribute [instance] CategoryObject.category

/-- The invertible part of the source's coarsification: morphisms are classes
of equivalences, rather than strict category isomorphisms. -/
instance categoryObjectGroupoid : Groupoid CategoryObject.{v₁, u₁} where
  Hom X Y := CategoryIso X.carrier Y.carrier
  id X := identity X.carrier
  comp p q := comp p q
  id_comp := identity_comp
  comp_id := comp_identity
  assoc := comp_assoc
  inv p := inverse p
  inv_comp := inverse_comp
  comp_inv := comp_inverse

/-- All categorical isomorphism classes, in the source's poly-morphism convention. -/
def fullCategoryPolyIso (X Y : CategoryObject.{v₁, u₁}) : Set (X ⟶ Y) :=
  Iut.SourceFaithful.SourcePolymorphisms.fullPolyIso X Y

/-- Every class is an isomorphism; the full poly-isomorphism retains every class. -/
theorem fullCategoryPolyIso_eq_univ (X Y : CategoryObject.{v₁, u₁}) :
    fullCategoryPolyIso X Y = Set.univ := by
  ext f
  rw [fullCategoryPolyIso, Iut.SourceFaithful.SourcePolymorphisms.mem_fullPolyIso_iff]
  simp only [Set.mem_univ, iff_true]
  infer_instance

/-- No equivalence class is discarded by passing to the full poly-isomorphism. -/
theorem classOf_mem_fullCategoryPolyIso {X Y : CategoryObject.{v₁, u₁}}
    (e : X.carrier ≌ Y.carrier) : classOf e ∈ fullCategoryPolyIso X Y := by
  rw [fullCategoryPolyIso_eq_univ]
  exact Set.mem_univ _

end Iut.SourceFaithful.SourceCategoryIsomorphisms
