import SourceFrobenioidDefs
import SourceLocalGlobalCollections

/-!
# The literal local structure-poly-morphism category of III Remark 3.9.5(ix), cQ3

Source: IUT III pp.141–142, (lc1), (lc2), followed by (lc-gl1)–(lc-gl3), (fQ1), (fQ2).
The local input is an ACTUAL Frobenioid presentation `P : C ⥤ Elem Φ` and an object
`B` (in the intended application `det^{⊗M}(φ(P_B))`). Linear means exactly
Frobenius degree one, as in FrdI Definition 1.2(i), and is not an arbitrary predicate.

An object carries the ENTIRE Aut(B)-orbit of a linear arrow X → B. No chosen
representative is part of the object, and no automorphisms of the source category
are identified as morphisms. Compatibility is expressed first by inclusion under
precomposition; orbit transitivity proves this is equivalent to exact equality of
the composed structure poly-morphism. Thus this does not weaken (lc2).

This is the general construction explicitly prescribed by cQ3, not an arithmetic
replacement model. Applying it to actual IUT local Frobenioids requires their actual
hull/determinant objects, realification/localization, and pullback Galois/unit data.
The file does not assume these exist, does not supply a scalar cQ3 quotient, and
proves no Corollary 3.12 comparison.
-/

universe w v u v' u'

namespace Iut.SourceFaithful.SourceFrobenioidStructurePoly

open CategoryTheory
open Iut.Frobenioid

variable {D : Type u} [Category.{v} D] {Φ : DivMonoid.{w} D}
variable {C : Type u'} [Category.{v'} C] (P : C ⥤ Elem Φ)
variable {X Y Z B : C}

/-- Exactly the target-automorphism orbit prescribed in cQ3 (lc1). -/
def targetOrbit (f : X ⟶ B) : Set (X ⟶ B) :=
  {g | ∃ a : B ≅ B, f ≫ a.hom = g}

@[simp] theorem mem_targetOrbit {f g : X ⟶ B} :
    g ∈ targetOrbit f ↔ ∃ a : B ≅ B, f ≫ a.hom = g := Iff.rfl

theorem self_mem_targetOrbit (f : X ⟶ B) : f ∈ targetOrbit f :=
  ⟨Iso.refl B, Category.comp_id f⟩

theorem postcompose_mem_targetOrbit {f g : X ⟶ B} (hg : g ∈ targetOrbit f)
    (a : B ≅ B) : g ≫ a.hom ∈ targetOrbit f := by
  obtain ⟨b, rfl⟩ := hg
  exact ⟨b.trans a, by simp only [Iso.trans_hom, Category.assoc]⟩

theorem targetOrbit_eq_of_mem {f g : X ⟶ B} (hg : g ∈ targetOrbit f) :
    targetOrbit g = targetOrbit f := by
  obtain ⟨a, rfl⟩ := hg
  apply Set.Subset.antisymm
  · rintro h ⟨b, rfl⟩
    exact ⟨a.trans b, by simp only [Iso.trans_hom, Category.assoc]⟩
  · rintro h ⟨b, rfl⟩
    exact ⟨a.symm.trans b, by simp⟩

theorem mem_targetOrbit_linear {f g : X ⟶ B} (hf : IsLinear P f)
    (hg : g ∈ targetOrbit f) : IsLinear P g := by
  obtain ⟨a, rfl⟩ := hg
  simp only [IsLinear, degFr_comp, degFr_of_isIso, one_mul]
  exact hf

/-- A local Frobenioid object with an Aut(B)-orbit of LINEAR structure arrows.
The orbit itself, and not a chosen representative, is stored. -/
structure Object (B : C) where
  obj : C
  structurePoly : Set (obj ⟶ B)
  isOrbit : ∃ f : obj ⟶ B, IsLinear P f ∧ structurePoly = targetOrbit f

namespace Object

variable {P}

theorem structurePoly_nonempty (A : Object P B) : A.structurePoly.Nonempty := by
  obtain ⟨f, hf, h⟩ := A.isOrbit
  exact ⟨f, h ▸ self_mem_targetOrbit f⟩

theorem structurePoly_linear (A : Object P B) {f : A.obj ⟶ B}
    (hf : f ∈ A.structurePoly) : IsLinear P f := by
  obtain ⟨g, hg, h⟩ := A.isOrbit
  exact mem_targetOrbit_linear P hg (h ▸ hf)

theorem structurePoly_postcompose (A : Object P B) {f : A.obj ⟶ B}
    (hf : f ∈ A.structurePoly) (a : B ≅ B) : f ≫ a.hom ∈ A.structurePoly := by
  obtain ⟨g, hg, h⟩ := A.isOrbit
  rw [h] at hf ⊢
  exact postcompose_mem_targetOrbit hf a

/-- Any member recovers the entire orbit. This makes representative choice irrelevant. -/
theorem structurePoly_eq_orbit (A : Object P B) {f : A.obj ⟶ B}
    (hf : f ∈ A.structurePoly) : A.structurePoly = targetOrbit f := by
  obtain ⟨g, hg, h⟩ := A.isOrbit
  rw [h] at hf ⊢
  exact (targetOrbit_eq_of_mem hf).symm

/-- (lc2): a morphism retains compatibility with the entire structure poly-morphism.
Inclusion here is proved equivalent to equality below; it discards no orbit members. -/
@[ext] structure Hom (A A' : Object P B) where
  arrow : A.obj ⟶ A'.obj
  comm : ∀ f ∈ A'.structurePoly, arrow ≫ f ∈ A.structurePoly

instance : Category (Object P B) where
  Hom A A' := Hom A A'
  id A := ⟨𝟙 A.obj, by intro f hf; simpa using hf⟩
  comp f g := ⟨f.arrow ≫ g.arrow, by
    intro h hh
    simpa only [Category.assoc] using f.comm (g.arrow ≫ h) (g.comm h hh)⟩
  id_comp f := by ext; exact Category.id_comp _
  comp_id f := by ext; exact Category.comp_id _
  assoc f g h := by ext; exact Category.assoc _ _ _

/-- The strict source compatibility equation for structure poly-morphisms. -/
theorem image_structurePoly (A A' : Object P B) (f : A ⟶ A') :
    (fun g : A'.obj ⟶ B => f.arrow ≫ g) '' A'.structurePoly = A.structurePoly := by
  apply Set.Subset.antisymm
  · rintro h ⟨g, hg, rfl⟩
    exact f.comm g hg
  · intro h hh
    obtain ⟨g, hg⟩ := A'.structurePoly_nonempty
    have hfg := f.comm g hg
    rw [A.structurePoly_eq_orbit hfg] at hh
    obtain ⟨a, rfl⟩ := hh
    exact ⟨g ≫ a.hom, A'.structurePoly_postcompose hg a, (Category.assoc _ _ _).symm⟩

/-- Every compatible arrow is linear: source and target structure arrows have degree one. -/
theorem hom_linear {A A' : Object P B} (f : A ⟶ A') : IsLinear P f.arrow := by
  obtain ⟨g, hg⟩ := A'.structurePoly_nonempty
  have hfg := A.structurePoly_linear (f.comm g hg)
  have hgl := A'.structurePoly_linear hg
  change degFr P g = 1 at hgl
  simpa only [IsLinear, degFr_comp, hgl, one_mul] using hfg

/-- Forget ONLY the structure orbit. Morphisms themselves are retained. -/
def forget (P : C ⥤ Elem Φ) (B : C) : Object P B ⥤ C where
  obj A := A.obj
  map f := f.arrow

instance : (forget P B).Faithful where
  map_injective := by intro A A' f g h; exact Hom.ext h

/-- Distinct compatible automorphisms remain distinct; no coarse orbit quotient is taken. -/
theorem forget_aut_injective (A : Object P B) :
    Function.Injective ((forget P B).mapIso : (A ≅ A) → _) := by
  intro a b h
  apply Iso.ext
  apply (forget P B).map_injective
  exact congrArg Iso.hom h

/-- Build an object from an actual linear structure arrow, taking its ENTIRE orbit. -/
def ofLinear (f : X ⟶ B) (hf : IsLinear P f) : Object P B :=
  ⟨X, targetOrbit f, f, hf, rfl⟩

/-- The target's own object retains all Aut(B), including unit automorphisms. -/
def target (P : C ⥤ Elem Φ) (B : C) : Object P B :=
  ofLinear (𝟙 B) (by simp [IsLinear])

/-- Every automorphism of the original target defines a compatible morphism. -/
def targetAut (a : B ≅ B) : target P B ≅ target P B where
  hom := ⟨a.hom, by
    rintro g ⟨b, rfl⟩
    exact ⟨a.trans b, by simp only [Iso.trans_hom, Category.id_comp]; rfl⟩⟩
  inv := ⟨a.inv, by
    rintro g ⟨b, rfl⟩
    exact ⟨a.symm.trans b, by simp only [Iso.trans_hom, Iso.symm_hom, Category.id_comp]; rfl⟩⟩
  hom_inv_id := by apply Hom.ext; exact a.hom_inv_id
  inv_hom_id := by apply Hom.ext; exact a.inv_hom_id

/-- Aut(B) has not been collapsed by forming structure POLY-morphisms. -/
theorem targetAut_injective : Function.Injective (targetAut (P := P) (B := B)) := by
  intro a b h
  apply Iso.ext
  exact congrArg (fun e => e.hom.arrow) h

@[simp] theorem forget_targetAut (a : B ≅ B) :
    (forget P B).mapIso (targetAut a) = a := by
  apply Iso.ext
  rfl

end Object

end Iut.SourceFaithful.SourceFrobenioidStructurePoly
