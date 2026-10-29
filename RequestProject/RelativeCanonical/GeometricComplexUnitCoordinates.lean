module
public import RequestProject.RelativeCanonical.GeometricComplexPointFibre
public import RequestProject.RelativeCanonical.PullbackUnitEndomorphism

/-!
# The actual point-fibre scalar is the original scheme evaluation

Uncompiled source. This identifies the canonical tilde/Gamma coordinates with
Spec's original global-sections isomorphism, then evaluates the actual pulled
unit endomorphism. No coefficient equality is assumed and no metric is defined.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.RelativeCanonical

/-- The canonical scalar unit sends a complex number to its original constant
structure-sheaf section. -/
theorem geometricComplexUnitFibreIso_inv_apply (c : ℂ) :
    geometricComplexUnitFibreIso.inv c =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom c := by
  rfl

/-- The inverse is the actual affine global-sections evaluation. -/
theorem geometricComplexUnitFibreIso_hom_apply
    (s : Γ(Spec (CommRingCat.of ℂ), ⊤)) :
    geometricComplexUnitFibreIso.hom s =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv s := by
  apply (ConcreteCategory.bijective_of_isIso
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom).1
  calc
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom
        (geometricComplexUnitFibreIso.hom s) =
      geometricComplexUnitFibreIso.inv (geometricComplexUnitFibreIso.hom s) :=
        (geometricComplexUnitFibreIso_inv_apply _).symm
    _ = s := geometricComplexUnitFibreIso.toLinearEquiv.symm_apply_apply s
    _ = (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom
        ((StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv s) := by
      exact (ConcreteCategory.congr_hom
        (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv_hom_id s).symm

/-- The coefficient is computed from the actual global-section map. -/
def geometricComplexUnitEndomorphismScalar
    (b : SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf ⟶
      SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf) : ℂ :=
  geometricComplexUnitFibreIso.hom
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map b
      (geometricComplexUnitFibreIso.inv 1))

theorem geometricComplexUnitEndomorphismScalar_eq
    (b : SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf ⟶
      SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf) :
    geometricComplexUnitEndomorphismScalar b =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
        (b.val.app (op ⊤) (1 : Γ(Spec (CommRingCat.of ℂ), ⊤))) := by
  change geometricComplexUnitFibreIso.hom
    (b.val.app (op ⊤) (geometricComplexUnitFibreIso.inv 1)) = _
  rw [geometricComplexUnitFibreIso_inv_apply, map_one,
    geometricComplexUnitFibreIso_hom_apply]

/-- Pulling a scalar sheaf endomorphism back to the original complex point
computes precisely its original coefficient's value at that point. -/
theorem geometricComplexUnitEndomorphismScalar_pullback
    {X : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (a : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf) :
    geometricComplexUnitEndomorphismScalar (pullbackUnitEndomorphism p a) =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
        (p.app ⊤ (a.val.app (op ⊤) (1 : Γ(X, ⊤)))) := by
  rw [geometricComplexUnitEndomorphismScalar_eq]
  congr 1
  exact pullbackUnitEndomorphism_apply_one p a ⊤

end ArithCoh.RelativeCanonical
