import Mathlib.CategoryTheory.Iso
import Mathlib.Data.Set.Insert

/-!
# Morphism-level poly-morphisms from IUT I, Section 0

Source: IUT I, Section 0, "Monoids and Categories", pp.33-34.
A poly-morphism is a subset of a hom-set. Composition includes *all* pairwise
composites and ignores multiplicities. A full poly-isomorphism includes *all*
isomorphisms; choosing one representative does not replace this collection.

Scope: objects and morphisms of an already specified category `C`, with object
universe `u` and hom universe `v`. This implements the morphism-level definition
on p.33. It does not implement the preceding special convention that an
"isomorphism between categories" is a natural-isomorphism class of equivalences,
or the associated coarsification of a 2-category. In particular, this file makes
no assertion that strict isomorphisms in `Cat` implement that convention.

No arithmetic objects, prime-strips, descent, or Corollary 3.12 are defined here.
-/

universe v u

namespace Iut.SourceFaithful.SourcePolymorphisms

open CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {W X Y Z : C}

/-- IUT I, Section 0: an unindexed collection, i.e. a subset of a hom-set. -/
abbrev PolyHom (X Y : C) := Set (X ⟶ Y)

/-- Composition in source order: first `P`, then `Q`, including all choices. -/
def comp (P : PolyHom X Y) (Q : PolyHom Y Z) : PolyHom X Z :=
  {h | ∃ f ∈ P, ∃ g ∈ Q, f ≫ g = h}

/-- A single ordinary morphism, regarded as a poly-morphism. -/
def singleton (f : X ⟶ Y) : PolyHom X Y := {f}

/-- The identity poly-morphism has one member. -/
def identity (X : C) : PolyHom X X := singleton (𝟙 X)

/-- The source's condition for a poly-morphism to be a poly-isomorphism. -/
def IsPolyIso (P : PolyHom X Y) : Prop := ∀ f ∈ P, IsIso f

/-- All isomorphisms, with no choice of representative or restriction on automorphisms. -/
def fullPolyIso (X Y : C) : PolyHom X Y :=
  {f | ∃ e : X ≅ Y, e.hom = f}

/-- The inverses of all isomorphisms in a poly-morphism. For a poly-isomorphism,
this inverts every member. -/
def inverse (P : PolyHom X Y) : PolyHom Y X :=
  {g | ∃ e : X ≅ Y, e.hom ∈ P ∧ e.inv = g}

@[simp] theorem mem_comp {P : PolyHom X Y} {Q : PolyHom Y Z} {h : X ⟶ Z} :
    h ∈ comp P Q ↔ ∃ f ∈ P, ∃ g ∈ Q, f ≫ g = h := Iff.rfl

@[simp] theorem mem_singleton {f g : X ⟶ Y} :
    f ∈ singleton g ↔ f = g := Set.mem_singleton_iff

@[simp] theorem mem_identity {f : X ⟶ X} :
    f ∈ identity X ↔ f = 𝟙 X := Set.mem_singleton_iff

theorem comp_assoc (P : PolyHom W X) (Q : PolyHom X Y) (R : PolyHom Y Z) :
    comp (comp P Q) R = comp P (comp Q R) := by
  ext h
  constructor
  · rintro ⟨_, ⟨f, hf, g, hg, rfl⟩, k, hk, rfl⟩
    exact ⟨f, hf, g ≫ k, ⟨g, hg, k, hk, rfl⟩, (Category.assoc f g k).symm⟩
  · rintro ⟨f, hf, _, ⟨g, hg, k, hk, rfl⟩, rfl⟩
    exact ⟨f ≫ g, ⟨f, hf, g, hg, rfl⟩, k, hk, Category.assoc f g k⟩

@[simp] theorem singleton_comp_singleton (f : X ⟶ Y) (g : Y ⟶ Z) :
    comp (singleton f) (singleton g) = singleton (f ≫ g) := by
  ext h
  constructor
  · rintro ⟨f', hf', g', hg', hh⟩
    simpa only [mem_singleton] using
      (show h = f ≫ g by simpa only [mem_singleton.mp hf', mem_singleton.mp hg'] using hh.symm)
  · intro hh
    exact ⟨f, by simp, g, by simp, (mem_singleton.mp hh).symm⟩

@[simp] theorem identity_comp (P : PolyHom X Y) : comp (identity X) P = P := by
  ext h
  constructor
  · rintro ⟨f, hf, g, hg, hh⟩
    have hf' := mem_identity.mp hf
    subst f
    simp only [Category.id_comp] at hh
    exact hh ▸ hg
  · intro hh
    exact ⟨𝟙 X, by simp, h, hh, Category.id_comp h⟩

@[simp] theorem comp_identity (P : PolyHom X Y) : comp P (identity Y) = P := by
  ext h
  constructor
  · rintro ⟨f, hf, g, hg, hh⟩
    have hg' := mem_identity.mp hg
    subst g
    simp only [Category.comp_id] at hh
    exact hh ▸ hf
  · intro hh
    exact ⟨h, hh, 𝟙 Y, by simp, Category.comp_id h⟩

theorem comp_mono {P P' : PolyHom X Y} {Q Q' : PolyHom Y Z}
    (hP : P ⊆ P') (hQ : Q ⊆ Q') : comp P Q ⊆ comp P' Q' := by
  rintro h ⟨f, hf, g, hg, rfl⟩
  exact ⟨f, hP hf, g, hQ hg, rfl⟩

theorem mem_fullPolyIso_iff (f : X ⟶ Y) : f ∈ fullPolyIso X Y ↔ IsIso f := by
  constructor
  · rintro ⟨e, rfl⟩
    infer_instance
  · intro hf
    letI := hf
    exact ⟨asIso f, rfl⟩

theorem isPolyIso_iff_subset_full (P : PolyHom X Y) :
    IsPolyIso P ↔ P ⊆ fullPolyIso X Y := by
  constructor
  · intro h f hf
    exact (mem_fullPolyIso_iff f).2 (h f hf)
  · intro h f hf
    exact (mem_fullPolyIso_iff f).1 (h hf)

theorem fullPolyIso_isPolyIso (X Y : C) : IsPolyIso (fullPolyIso X Y) :=
  (isPolyIso_iff_subset_full _).2 (fun _ hf => hf)

theorem isPolyIso_comp {P : PolyHom X Y} {Q : PolyHom Y Z}
    (hP : IsPolyIso P) (hQ : IsPolyIso Q) : IsPolyIso (comp P Q) := by
  rintro h ⟨f, hf, g, hg, rfl⟩
  letI := hP f hf
  letI := hQ g hg
  infer_instance

/-- If the first intermediate leg has an isomorphism, every isomorphism of the
endpoints factors through it. No representative is chosen for the resulting set. -/
theorem fullPolyIso_comp_fullPolyIso (e : X ≅ Y) :
    comp (fullPolyIso X Y) (fullPolyIso Y Z) = fullPolyIso X Z := by
  ext h
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, _, ⟨g, rfl⟩, rfl⟩
    exact ⟨f.trans g, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨e.hom, ⟨e, rfl⟩, (e.symm.trans f).hom,
      ⟨e.symm.trans f, rfl⟩, by simp⟩

theorem fullPolyIso_comp_fullPolyIso_of_nonempty (hXY : Nonempty (X ≅ Y)) :
    comp (fullPolyIso X Y) (fullPolyIso Y Z) = fullPolyIso X Z := by
  obtain ⟨e⟩ := hXY
  exact fullPolyIso_comp_fullPolyIso e

@[simp] theorem inverse_fullPolyIso (X Y : C) :
    inverse (fullPolyIso X Y) = fullPolyIso Y X := by
  ext g
  constructor
  · rintro ⟨e, _, rfl⟩
    exact ⟨e.symm, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e.symm, ⟨e.symm, rfl⟩, rfl⟩

/-- The loop retains every automorphism. Independent inverse choices must not
be replaced by correlated pairs `(f, f⁻¹)`. -/
theorem fullPolyIso_comp_inverse (e : X ≅ Y) :
    comp (fullPolyIso X Y) (inverse (fullPolyIso X Y)) = fullPolyIso X X := by
  rw [inverse_fullPolyIso]
  exact fullPolyIso_comp_fullPolyIso e

theorem inverse_comp_fullPolyIso (e : X ≅ Y) :
    comp (inverse (fullPolyIso X Y)) (fullPolyIso X Y) = fullPolyIso Y Y := by
  rw [inverse_fullPolyIso]
  exact fullPolyIso_comp_fullPolyIso e.symm

theorem automorphism_mem_full_loop (e : X ≅ Y) (a : X ≅ X) :
    a.hom ∈ comp (fullPolyIso X Y) (inverse (fullPolyIso X Y)) := by
  rw [fullPolyIso_comp_inverse e]
  exact ⟨a, rfl⟩

/-- Exact criterion: the full loop is a singleton only when all automorphisms
of its base object are the identity. No nontrivial automorphism is assumed away. -/
theorem full_loop_eq_identity_iff (e : X ≅ Y) :
    comp (fullPolyIso X Y) (inverse (fullPolyIso X Y)) = identity X ↔
      ∀ a : X ≅ X, a.hom = 𝟙 X := by
  rw [fullPolyIso_comp_inverse e]
  constructor
  · intro h a
    have ha : a.hom ∈ fullPolyIso X X := ⟨a, rfl⟩
    rw [h] at ha
    exact mem_identity.mp ha
  · intro h
    ext f
    constructor
    · rintro ⟨a, rfl⟩
      exact mem_identity.mpr (h a)
    · intro hf
      exact ⟨Iso.refl X, (mem_identity.mp hf).symm⟩

theorem full_loop_ne_identity_of_nonidentity (e : X ≅ Y) (a : X ≅ X)
    (ha : a.hom ≠ 𝟙 X) :
    comp (fullPolyIso X Y) (inverse (fullPolyIso X Y)) ≠ identity X := by
  intro h
  exact ha ((full_loop_eq_identity_iff e).1 h a)

end Iut.SourceFaithful.SourcePolymorphisms
