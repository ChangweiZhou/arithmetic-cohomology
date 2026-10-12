import RequestProject.RelativeCanonical.SectionCartierPointDualCanonical
import RequestProject.RelativeCanonical.SectionCartierPointInclusionOffPole

/-! The original canonical section is the unit of an intrinsic off-pole
coordinate on the actual O(p) fibre. The coordinate is induced by the
original ideal inclusion and the evaluation-preserving point-dual map. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
  [IsSeparated f] [SmoothOfRelativeDimension 1 f]
  (p q : Spec (CommRingCat.of ℂ) ⟶ X)
  (hp : p ≫ f = 𝟙 _) (hq : q ≫ f = 𝟙 _) (hne : q ≠ p)

/-- The original ideal inclusion itself trivializes its point fibre. -/
def sectionCartierOffPoleInclusionEquiv :
    GeometricComplexPointFibre p.ker.toModules q ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective (cartierGeometricPointInclusion p.ker q)
    (sectionCartierGeometricPointInclusion_bijective_of_ne f p q hp hq hne)

/-- An intrinsic coordinate on the actual original dual-ideal point fibre. -/
def sectionCartierDualOffPoleCoordinate :
    GeometricComplexPointFibre (dual p.ker.toModules) q ≃ₗ[ℂ] ℂ :=
  (sectionCartierPointDualComparison f p hp q).trans
    ((sectionCartierOffPoleInclusionEquiv f p q hp hq hne).dualMap.symm.trans
      (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ))

/-- Its value is literal evaluation on the vector whose original inclusion
is one. -/
theorem sectionCartierDualOffPoleCoordinate_apply
    (s : GeometricComplexPointFibre (dual p.ker.toModules) q) :
    sectionCartierDualOffPoleCoordinate f p q hp hq hne s =
      sectionCartierPointDualComparison f p hp q s
        ((sectionCartierOffPoleInclusionEquiv f p q hp hq hne).symm 1) := rfl

/-- The original canonical section, rather than a supplied chosen vector,
has coordinate one away from the pole. -/
theorem sectionCartierDualOffPoleCoordinate_canonical :
    sectionCartierDualOffPoleCoordinate f p q hp hq hne
      (cartierCanonicalDualPoint p.ker q) = 1 := by
  rw [sectionCartierDualOffPoleCoordinate_apply,
    sectionCartierPointDualComparison_canonical]
  exact (sectionCartierOffPoleInclusionEquiv f p q hp hq hne).apply_symm_apply 1

end ArithCoh.RelativeCanonical
