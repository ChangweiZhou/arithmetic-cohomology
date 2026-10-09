module

public import RequestProject.Mumford.SymmetricSquareIntegralSheaf

/-!
# Genuine coordinate-transition cocycles of the integral quotient sheaf

The coordinate maps compare the actual quadratic presentations obtained
from `θ' = uθ + v`. Their induced quotient maps are checked on actual
quotient representatives and commute with the original difference map.
Identity and composition follow from the proved algebra and quotient
inverse laws. Applying the associated-module functor gives a genuine
sheaf cocycle over the original coefficient scheme. This does not assume
or construct a global symmetric square or an effective descent datum.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite

namespace ArithCoh.Mumford.SymmetricSquareIntegralCocycle

open SymmetricSquareChart SymmetricSquareIntegralQuotient
  SymmetricSquareIntegralDiagonal SymmetricSquareIntegralTransitions
  SymmetricSquareIntegralSheaf

variable (R : Type) [CommRing R]
variable (u₁ u₂ u₃ : (CoefficientRing R)ˣ) (v₁ v₂ v₃ : CoefficientRing R)

/-- The coordinate map is an actual isomorphism of the two quadratic algebras. -/
def coordinateChange : ChangedRing R u₁ v₁ ≃ₐ[CoefficientRing R] ChangedRing R u₂ v₂ :=
  (coordinateEquiv R u₁ v₁).trans (coordinateEquiv R u₂ v₂).symm

theorem coordinateChange_original (z : ChangedRing R u₁ v₁) :
    toOriginal R u₂ v₂ (coordinateChange R u₁ u₂ v₁ v₂ z) =
      toOriginal R u₁ v₁ z := by
  exact (coordinateEquiv R u₂ v₂).apply_symm_apply _

theorem coordinateChange_star (z : ChangedRing R u₁ v₁) :
    coordinateChange R u₁ u₂ v₁ v₂ (star z) =
      star (coordinateChange R u₁ u₂ v₁ v₂ z) := by
  apply toOriginal_injective R u₂ v₂
  rw [coordinateChange_original, toOriginal_star, toOriginal_star,
    coordinateChange_original]

theorem coordinateChange_self :
    coordinateChange R u₁ u₁ v₁ v₁ = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro z
  exact (coordinateEquiv R u₁ v₁).symm_apply_apply z

theorem coordinateChange_comp :
    (coordinateChange R u₁ u₂ v₁ v₂).trans
      (coordinateChange R u₂ u₃ v₂ v₃) = coordinateChange R u₁ u₃ v₁ v₃ := by
  apply AlgEquiv.ext
  intro z
  simp only [coordinateChange, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]

/-- This quotient transition uses the already proved actual induced algebra maps. -/
def quotientChange : ChangedQuotient R u₁ v₁ ≃ₗ[CoefficientRing R]
    ChangedQuotient R u₂ v₂ :=
  (quotientTransitionEquiv R u₁ v₁).trans (quotientTransitionEquiv R u₂ v₂).symm

theorem quotientChange_original (z : ChangedQuotient R u₁ v₁) :
    quotientTransition R u₂ v₂ (quotientChange R u₁ u₂ v₁ v₂ z) =
      quotientTransition R u₁ v₁ z := by
  exact (quotientTransitionEquiv R u₂ v₂).apply_symm_apply _

/-- The quotient transition is induced by the actual algebra coordinate change. -/
theorem quotientChange_mk (z : ChangedRing R u₁ v₁) :
    quotientChange R u₁ u₂ v₁ v₂ (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (coordinateChange R u₁ u₂ v₁ v₂ z) := by
  apply (quotientTransition_bijective R u₂ v₂).1
  rw [quotientChange_original, quotientTransition_mk, quotientTransition_mk,
    coordinateChange_original]

theorem quotientChange_coordinate (z : ChangedQuotient R u₁ v₁) :
    changedQuotientEquiv R u₂ v₂ (quotientChange R u₁ u₂ v₁ v₂ z) =
      (↑(u₂⁻¹) : CoefficientRing R) *
        ((↑u₁ : CoefficientRing R) * changedQuotientEquiv R u₁ v₁ z) := by
  have h := congrArg (quotientEquiv R) (quotientChange_original R u₁ u₂ v₁ v₂ z)
  rw [quotientTransition_coordinate, quotientTransition_coordinate] at h
  have hi := congrArg (fun b : CoefficientRing R => ↑(u₂⁻¹) * b) h
  simpa only [← mul_assoc, u₂.inv_mul, one_mul] using hi

theorem quotientChange_self :
    quotientChange R u₁ u₁ v₁ v₁ = LinearEquiv.refl (CoefficientRing R) _ := by
  apply LinearEquiv.ext
  intro z
  exact (quotientTransitionEquiv R u₁ v₁).symm_apply_apply z

theorem quotientChange_comp :
    (quotientChange R u₁ u₂ v₁ v₂).trans
      (quotientChange R u₂ u₃ v₂ v₃) = quotientChange R u₁ u₃ v₁ v₃ := by
  apply LinearEquiv.ext
  intro z
  simp only [quotientChange, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

def moduleTransition : changedQuotientModule R u₁ v₁ ⟶ changedQuotientModule R u₂ v₂ :=
  (quotientChange R u₁ u₂ v₁ v₂).toModuleIso.hom

theorem moduleTransition_self : moduleTransition R u₁ u₁ v₁ v₁ = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact LinearEquiv.congr_fun (quotientChange_self R u₁ v₁) z

theorem moduleTransition_comp :
    moduleTransition R u₁ u₂ v₁ v₂ ≫ moduleTransition R u₂ u₃ v₂ v₃ =
      moduleTransition R u₁ u₃ v₁ v₃ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact LinearEquiv.congr_fun (quotientChange_comp R u₁ u₂ u₃ v₁ v₂ v₃) z

/-- The actual difference map commutes with changes between any two presentations. -/
theorem moduleTransition_difference :
    moduleTransition R u₁ u₂ v₁ v₂ ≫ changedDifferenceModule R u₂ v₂ =
      changedDifferenceModule R u₁ v₁ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact congrArg (quotientToFixed R) (quotientChange_original R u₁ u₂ v₁ v₂ z)

def sheafTransition : changedQuotientSheaf R u₁ v₁ ≅ changedQuotientSheaf R u₂ v₂ :=
  (tilde.functor (baseRing R)).mapIso (quotientChange R u₁ u₂ v₁ v₂).toModuleIso

theorem sheafTransition_self : (sheafTransition R u₁ u₁ v₁ v₁).hom = 𝟙 _ := by
  change (tilde.functor (baseRing R)).map (moduleTransition R u₁ u₁ v₁ v₁) = _
  rw [moduleTransition_self]
  exact CategoryTheory.Functor.map_id _ _

/-- The sheaf transition maps obey the genuine composition cocycle. -/
theorem sheafTransition_comp :
    (sheafTransition R u₁ u₂ v₁ v₂).hom ≫ (sheafTransition R u₂ u₃ v₂ v₃).hom =
      (sheafTransition R u₁ u₃ v₁ v₃).hom := by
  simp only [sheafTransition, Functor.mapIso_hom]
  rw [← Functor.map_comp]
  exact congrArg (tilde.functor (baseRing R)).map
    (moduleTransition_comp R u₁ u₂ u₃ v₁ v₂ v₃)

theorem sheafTransition_difference :
    (sheafTransition R u₁ u₂ v₁ v₂).hom ≫
      (tilde.functor (baseRing R)).map (changedDifferenceModule R u₂ v₂) =
        (tilde.functor (baseRing R)).map (changedDifferenceModule R u₁ v₁) := by
  simp only [sheafTransition, Functor.mapIso_hom]
  rw [← Functor.map_comp]
  exact congrArg (tilde.functor (baseRing R)).map
    (moduleTransition_difference R u₁ u₂ v₁ v₂)

/-- The same transition is the actual section map on every open of `Spec B`. -/
theorem sheafTransition_toOpen (U : (SymmetricSquareAffineCover.coefficientScheme R).Opens) :
    tilde.toOpen (R := baseRing R) (changedQuotientModule R u₁ v₁) U ≫
      (modulesSpecToSheaf.map (sheafTransition R u₁ u₂ v₁ v₂).hom).val.app (op U) =
        moduleTransition R u₁ u₂ v₁ v₂ ≫
          tilde.toOpen (R := baseRing R) (changedQuotientModule R u₂ v₂) U :=
  tilde.toOpen_map_app _ U

end ArithCoh.Mumford.SymmetricSquareIntegralCocycle
