import RequestProject.RelativeCanonical.CartierGeometricPointFrameChange
import Mathlib.Analysis.Normed.Field.Basic

/-! The original point-fibre coordinate transformation gives this literal
ratio identity. The analytic coefficient transformation is attached separately. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical

theorem cartierGeometricPointCoordinates_norm_ratio_change
    {X : Scheme.{0}} (I : X.IdealSheafData) (U : X.affineOpens)
    (t₁ t₂ : Γ(X, U.1))
    (ht₁ : t₁ ∈ nonZeroDivisors Γ(X, U.1))
    (ht₂ : t₂ ∈ nonZeroDivisors Γ(X, U.1))
    (h₁ : I.ideal U = Ideal.span {t₁}) (h₂ : I.ideal U = Ideal.span {t₂})
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (hp : Set.range p ⊆ (U.1 : Set X))
    (u : Γ(X, U.1)) (hu : t₂ = u * t₁)
    (v : GeometricComplexPointFibre I.toModules p) (d : ℝ) :
    ‖cartierGeometricPointCoordinates I U t₁ ht₁ h₁ p hp v‖ / d =
      ‖cartierGeometricPointCoordinates I U t₂ ht₂ h₂ p hp v‖ /
        (d / ‖cartierPointEquationEvaluation U p hp u‖) := by
  rw [cartierGeometricPointCoordinates_change I U t₁ t₂ ht₁ ht₂ h₁ h₂ p hp u hu v,
    norm_mul, div_div_eq_mul_div]
  exact congrArg (fun x : ℝ => x / d) (mul_comm _ _)

end ArithCoh.RelativeCanonical
