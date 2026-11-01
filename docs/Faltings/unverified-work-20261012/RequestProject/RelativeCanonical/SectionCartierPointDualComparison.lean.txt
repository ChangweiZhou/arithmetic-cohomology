import RequestProject.RelativeCanonical.GeometricComplexPointDualOverlap
import RequestProject.RelativeCanonical.SectionCartierGeometricPointAt

/-! The original section divisor produces an intrinsic comparison from the
actual dual-sheaf point fibre to the dual of the actual ideal point fibre.
Its agreement with every original local equation is derived by overlap
independence. No local frame, pairing, or comparison is an input. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
  [IsSeparated f] [SmoothOfRelativeDimension 1 f]
  (p : Spec (CommRingCat.of ℂ) ⟶ X) (hp : p ≫ f = 𝟙 _)
  (q : Spec (CommRingCat.of ℂ) ⟶ X)

include f hp in
/-- The original geometry constructs the comparison, with simultaneous
agreement for every genuine regular Cartier chart around the point. -/
theorem sectionCartierPointDualComparison_exists :
    ∃ B : GeometricComplexPointFibre (dual p.ker.toModules) q ≃ₗ[ℂ]
        Module.Dual ℂ (GeometricComplexPointFibre p.ker.toModules q),
      ∀ (U : X.affineOpens) (t : Γ(X, U.1))
        (ht : t ∈ nonZeroDivisors Γ(X, U.1))
        (hI : p.ker.ideal U = Ideal.span {t})
        (hq : Set.range q ⊆ (U.1 : Set X)),
        B = geometricComplexPointDualComparisonOfFrame p.ker.toModules q U.1
          (cartierPointLift U q hq) (cartierPointLift_fac U q hq)
          (p.ker.regularEquationSection U t hI)
          (p.ker.isFrameOn_regularEquationSection U ht hI) := by
  obtain ⟨V, hV, hqV, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : X.Opens)) (x := q default) (by simp)
  obtain ⟨a, t, ht, hI, hq, _⟩ :=
    sectionCartierGeometricPointFrame_exists_at f p hp q ⟨V, hV⟩ hqV
  let U := X.affineBasicOpen a
  refine ⟨geometricComplexPointDualComparisonOfFrame p.ker.toModules q U.1
    (cartierPointLift U q hq) (cartierPointLift_fac U q hq)
    (p.ker.regularEquationSection U t hI)
    (p.ker.isFrameOn_regularEquationSection U ht hI), ?_⟩
  intro W u hu hJ hqW
  exact geometricComplexPointDualComparisonOfFrame_overlap p.ker.toModules q U.1 W.1
    (cartierPointLift U q hq) (cartierPointLift_fac U q hq)
    (cartierPointLift W q hqW) (cartierPointLift_fac W q hqW) hq hqW
    (p.ker.regularEquationSection U t hI) (p.ker.isFrameOn_regularEquationSection U ht hI)
    (p.ker.regularEquationSection W u hJ) (p.ker.isFrameOn_regularEquationSection W hu hJ)

/-- This comparison has the original two point-pullback carriers and no
chosen chart in its interface. -/
def sectionCartierPointDualComparison :
    GeometricComplexPointFibre (dual p.ker.toModules) q ≃ₗ[ℂ]
      Module.Dual ℂ (GeometricComplexPointFibre p.ker.toModules q) :=
  (sectionCartierPointDualComparison_exists f p hp q).choose

/-- Every original local equation computes the same comparison. -/
theorem sectionCartierPointDualComparison_eq_chart
    (U : X.affineOpens) (t : Γ(X, U.1))
    (ht : t ∈ nonZeroDivisors Γ(X, U.1))
    (hI : p.ker.ideal U = Ideal.span {t})
    (hq : Set.range q ⊆ (U.1 : Set X)) :
    sectionCartierPointDualComparison f p hp q =
      geometricComplexPointDualComparisonOfFrame p.ker.toModules q U.1
        (cartierPointLift U q hq) (cartierPointLift_fac U q hq)
        (p.ker.regularEquationSection U t hI)
        (p.ker.isFrameOn_regularEquationSection U ht hI) :=
  (sectionCartierPointDualComparison_exists f p hp q).choose_spec U t ht hI hq

end ArithCoh.RelativeCanonical
