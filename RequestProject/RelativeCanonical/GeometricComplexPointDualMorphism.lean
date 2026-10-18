import RequestProject.RelativeCanonical.GeometricComplexPointDualEvaluation
import RequestProject.RelativeCanonical.GeometricComplexPointFunctional
import RequestProject.RelativeCanonical.OriginalModuleHomSection

/-! The point-dual comparison sends the section of the original dual sheaf
coming from an original morphism to the functional induced by its actual
point pullback. The Cartier application will use the literal ideal inclusion. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (F : X.Modules)
  (p : Spec (CommRingCat.of ℂ) ⟶ X)
  (U : X.Opens) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
  (hp : pU ≫ U.ι = p) (hpU : Set.range p ⊆ (U : Set X))
  (ξ : Γ(F, U)) (hξ : IsFrameOn ξ U)

/-- The equality is on the genuine original fibre and uses the independent
pullback of the original sheaf morphism, rather than a coordinate definition. -/
theorem geometricComplexPointDualComparisonOfFrame_morphism
    (φ : F ⟶ SheafOfModules.unit X.ringCatSheaf) :
    geometricComplexPointDualComparisonOfFrame F p U pU hp ξ hξ
      (geometricComplexPointSection (dual F) p U hpU (originalModuleHomSection φ U)) =
      geometricComplexPointFunctional F p φ := by
  let c := geometricComplexPointFibreCoordinates F p U pU hp
    (sectionFrameRestrictionUnitIso F U ξ hξ)
  let e := geometricComplexPointSection F p U hpU ξ
  have he : c e = 1 :=
    geometricComplexPointFibreCoordinates_section F p U pU hp hpU ξ hξ
  have hvalue : geometricComplexPointDualComparisonOfFrame F p U pU hp ξ hξ
      (geometricComplexPointSection (dual F) p U hpU (originalModuleHomSection φ U)) e =
      geometricComplexPointFunctional F p φ e := by
    rw [geometricComplexPointDualComparisonOfFrame_sections,
      originalModuleHomSection_eval, geometricComplexPointFunctional_section]
  apply LinearMap.ext
  intro v
  have hv : v = c v • e := by
    apply c.injective
    rw [c.map_smul, he, smul_eq_mul, mul_one]
  rw [hv,
    (geometricComplexPointDualComparisonOfFrame F p U pU hp ξ hξ
      (geometricComplexPointSection (dual F) p U hpU
        (originalModuleHomSection φ U))).map_smul,
    (geometricComplexPointFunctional F p φ).map_smul, hvalue]

end ArithCoh.RelativeCanonical
