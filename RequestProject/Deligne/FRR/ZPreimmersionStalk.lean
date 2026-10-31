import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # Stalks and residue fields along preimmersions (worker wF1, row Z15 (a))

General scheme-theoretic facts, Mathlib only.
* `frrZ_residueFieldMap_bijective` / instance `frrZ_residueFieldMap_isIso`: a morphism `g : X ⟶ Y`
  surjective on stalks (e.g. a preimmersion: a fibre inclusion `f.fiberι s`, or the generic-fibre
  inclusion) induces isomorphisms of residue fields `κ(g x) ≅ κ(x)`.
* `frrZ_stalkMap_bijective` / instance `frrZ_stalkMap_isIso`: if moreover `g` is flat, its stalk maps
  are isomorphisms (a flat local surjection is faithfully flat, hence injective). For the generic
  fibre `X_K → X` (base change of `Spec K → Spec R`, a flat preimmersion) this is `O_{X,ι x} ≅ O_{X_K,x}`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Deligne.FRR
universe u
variable {X Y : Scheme.{u}} (g : X ⟶ Y)

theorem frrZ_residueFieldMap_bijective [SurjectiveOnStalks g] (x : X) :
    Function.Bijective (g.residueFieldMap x) := by
  refine ⟨(g.residueFieldMap x).hom.injective, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨b, rfl⟩ := g.stalkMap_surjective x a
  refine ⟨Y.residue (g x) b, ?_⟩
  have h := congrArg (fun φ => φ.hom b) (Scheme.residue_residueFieldMap g x)
  simpa using h

theorem frrZ_stalkMap_bijective [SurjectiveOnStalks g] [Flat g] (x : X) :
    Function.Bijective (g.stalkMap x) := by
  refine ⟨?_, g.stalkMap_surjective x⟩
  have hfl := Flat.stalkMap g x
  letI := (g.stalkMap x).hom.toAlgebra
  haveI : Module.Flat (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) := hfl
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom
    (A := Y.presheaf.stalk (g x)) (B := X.presheaf.stalk x)
  exact RingHom.FaithfullyFlat.injective (RingHom.faithfullyFlat_algebraMap_iff.mpr this)

instance frrZ_stalkMap_isIso [SurjectiveOnStalks g] [Flat g] (x : X) : IsIso (g.stalkMap x) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (frrZ_stalkMap_bijective g x)

instance frrZ_residueFieldMap_isIso [SurjectiveOnStalks g] (x : X) :
    IsIso (g.residueFieldMap x) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (frrZ_residueFieldMap_bijective g x)

end ArithCoh.Deligne.FRR
