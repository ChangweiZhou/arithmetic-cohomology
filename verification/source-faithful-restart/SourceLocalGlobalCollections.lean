import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Endomorphism

/-!
# The local-global collections in IUT III, Remark 3.9.5(ix), (cQ3)

The source, pp.141-142, specifies a category with objects consisting of
(lc-gl1) local objects, (lc-gl2) one global object, and (lc-gl3) localization
isomorphisms. Morphisms are compatible collections of morphisms.

We implement exactly that general categorical construction, keeping all the
localization isomorphisms and their compatibility equations. The input local
categories may be either the source's structure-poly-morphism categories or
the original Frobenioids. The corresponding functor forgets the decorations
but retains the SAME global object and localization isomorphisms.

Scope: the general category explicitly described by the source, not an
arithmetic replacement model. The actual local/global Frobenioids,
realification/localization functors, prime/place correspondence, and local
structure-poly-morphism categories have to be supplied before an IUT
instance exists. No quotient universal property, faithful arithmetic
Galois/unit action, descent comparison, or numerical consequence is asserted
merely from defining this category.
-/

universe uV uG uL uR uM vG vL vR vM

namespace Iut.SourceFaithful.SourceLocalGlobalCollections

open CategoryTheory

variable {V : Type uV}
variable {G : Type uG} [Category.{vG} G]
variable {L : V → Type uL} [∀ v, Category.{vL} (L v)]
variable {R : V → Type uR} [∀ v, Category.{vR} (R v)]

/-- The source's (lc-gl1), (lc-gl2), (lc-gl3). All localization data are retained. -/
structure Collection (realify : ∀ v, L v ⥤ R v) (localize : ∀ v, G ⥤ R v) where
  localObj : ∀ v, L v
  globalObj : G
  localization : ∀ v, (realify v).obj (localObj v) ≅ (localize v).obj globalObj

namespace Collection

variable {realify : ∀ v, L v ⥤ R v} {localize : ∀ v, G ⥤ R v}

/-- Compatibility of the ENTIRE collection, not unrelated component morphisms. -/
@[ext] structure Hom (X Y : Collection realify localize) where
  localMap : ∀ v, X.localObj v ⟶ Y.localObj v
  globalMap : X.globalObj ⟶ Y.globalObj
  comm : ∀ v, (realify v).map (localMap v) ≫ (Y.localization v).hom =
    (X.localization v).hom ≫ (localize v).map globalMap

instance : Category (Collection realify localize) where
  Hom X Y := Hom X Y
  id X := ⟨fun v => 𝟙 (X.localObj v), 𝟙 X.globalObj, by intro v; simp⟩
  comp f g := ⟨fun v => f.localMap v ≫ g.localMap v, f.globalMap ≫ g.globalMap, by
    intro v
    rw [(realify v).map_comp, Category.assoc, g.comm v, ← Category.assoc,
      f.comm v, Category.assoc, (localize v).map_comp]⟩
  id_comp f := by ext <;> simp
  comp_id f := by ext <;> simp
  assoc f g h := by ext <;> simp [Category.assoc]

/-- Projection to the ACTUAL global object of the collection. -/
def globalProjection (realify : ∀ v, L v ⥤ R v) (localize : ∀ v, G ⥤ R v) :
    Collection realify localize ⥤ G where
  obj X := X.globalObj
  map f := f.globalMap

/-- Projection to a specified local object of the collection. -/
def localProjection (realify : ∀ v, L v ⥤ R v) (localize : ∀ v, G ⥤ R v) (v : V) :
    Collection realify localize ⥤ L v where
  obj X := X.localObj v
  map f := f.localMap v

/-- The retained localization family is a NATURAL isomorphism on collections. -/
def localizationNatIso (realify : ∀ v, L v ⥤ R v) (localize : ∀ v, G ⥤ R v)
    (v : V) :
    localProjection realify localize v ⋙ realify v ≅
      globalProjection realify localize ⋙ localize v :=
  NatIso.ofComponents (fun X => X.localization v) (fun f => f.comm v)

/-- Componentwise isomorphisms define an isomorphism of the WHOLE collection
only with the localization compatibility squares. -/
def isoOfComponents {X Y : Collection realify localize}
    (localIso : ∀ v, X.localObj v ≅ Y.localObj v)
    (globalIso : X.globalObj ≅ Y.globalObj)
    (comm : ∀ v, (realify v).map (localIso v).hom ≫ (Y.localization v).hom =
      (X.localization v).hom ≫ (localize v).map globalIso.hom) : X ≅ Y where
  hom := ⟨fun v => (localIso v).hom, globalIso.hom, comm⟩
  inv := ⟨fun v => (localIso v).inv, globalIso.inv, by
    intro v
    apply (cancel_mono ((localize v).map globalIso.hom)).1
    simp only [Category.assoc, ← (localize v).map_comp, globalIso.inv_hom_id,
      (localize v).map_id, Category.comp_id]
    rw [← comm v, ← Category.assoc, ← (realify v).map_comp,
      (localIso v).inv_hom_id, (realify v).map_id, Category.id_comp]⟩
  hom_inv_id := by
    apply Hom.ext
    · funext v
      exact (localIso v).hom_inv_id
    · exact globalIso.hom_inv_id
  inv_hom_id := by
    apply Hom.ext
    · funext v
      exact (localIso v).inv_hom_id
    · exact globalIso.inv_hom_id

/-- An isomorphism of collections always satisfies the localization squares. -/
theorem iso_localization_comm {X Y : Collection realify localize} (e : X ≅ Y) (v : V) :
    (realify v).map (e.hom.localMap v) ≫ (Y.localization v).hom =
      (X.localization v).hom ≫ (localize v).map e.hom.globalMap := e.hom.comm v

variable {M : V → Type uM} [∀ v, Category.{vM} (M v)]

/-- The functor from local-global structure-poly-morphism collections to
ordinary local-global collections: forget local decoration, retaining gluing. -/
def forgetLocalStructure (Q : ∀ v, M v ⥤ L v)
    (realify : ∀ v, L v ⥤ R v) (localize : ∀ v, G ⥤ R v) :
    Collection (fun v => Q v ⋙ realify v) localize ⥤ Collection realify localize where
  obj X := ⟨fun v => (Q v).obj (X.localObj v), X.globalObj, X.localization⟩
  map f := ⟨fun v => (Q v).map (f.localMap v), f.globalMap, f.comm⟩
  map_id X := by
    apply Hom.ext
    · funext v
      exact (Q v).map_id (X.localObj v)
    · rfl
  map_comp f g := by
    apply Hom.ext
    · funext v
      exact (Q v).map_comp (f.localMap v) (g.localMap v)
    · rfl

/-- The global object is not replaced during this forgetting operation. -/
@[simp] theorem forgetLocalStructure_global (Q : ∀ v, M v ⥤ L v)
    (X : Collection (fun v => Q v ⋙ realify v) localize) :
    ((forgetLocalStructure Q realify localize).obj X).globalObj = X.globalObj := rfl

/-- The original localization isomorphism is retained literally. -/
@[simp] theorem forgetLocalStructure_localization (Q : ∀ v, M v ⥤ L v)
    (X : Collection (fun v => Q v ⋙ realify v) localize) (v : V) :
    (((forgetLocalStructure Q realify localize).obj X).localization v) =
      X.localization v := rfl

/-- Forgetting local structure preserves the entire localization square. -/
theorem forgetLocalStructure_comm (Q : ∀ v, M v ⥤ L v)
    {X Y : Collection (fun v => Q v ⋙ realify v) localize} (f : X ⟶ Y) (v : V) :
    (realify v).map (((forgetLocalStructure Q realify localize).map f).localMap v) ≫
        (Y.localization v).hom =
      (X.localization v).hom ≫ (localize v).map f.globalMap := f.comm v

/-- If the local forgetting functors are faithful, the global glued functor
is faithful as well. This hypothesis is explicit, not assumed for IUT. -/
instance forgetLocalStructure_faithful (Q : ∀ v, M v ⥤ L v)
    [∀ v, (Q v).Faithful] : (forgetLocalStructure Q realify localize).Faithful where
  map_injective := by
    intro X Y f g h
    apply Hom.ext
    · funext v
      apply (Q v).map_injective
      exact congrArg (fun k => k.localMap v) h
    · exact congrArg (fun k => k.globalMap) h

/-- Distinct glued automorphisms cannot collapse under faithful local forgetting.
No arithmetic Galois/unit action or its faithfulness is inferred from this lemma. -/
theorem forgetLocalStructure_aut_injective (Q : ∀ v, M v ⥤ L v)
    [∀ v, (Q v).Faithful] (X : Collection (fun v => Q v ⋙ realify v) localize) :
    Function.Injective ((forgetLocalStructure Q realify localize).mapIso :
      (X ≅ X) → _) := by
  intro a b h
  apply Iso.ext
  apply (forgetLocalStructure Q realify localize).map_injective
  exact congrArg Iso.hom h

end Collection

end Iut.SourceFaithful.SourceLocalGlobalCollections
