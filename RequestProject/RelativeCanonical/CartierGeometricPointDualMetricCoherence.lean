import RequestProject.RelativeCanonical.CartierGeometricPointDualGreenMetric
import RequestProject.RelativeCanonical.GeometricComplexPointDualIndependence
import RequestProject.RelativeCanonical.CartierGeometricPointFrameChange

/-!
# Original Cartier dual-fibre metric: equation-change coherence

This establishes a previously missing genuine-fibre gluing law.  Two regular
equations for the same original Cartier ideal on the same affine open have
dual-fibre coordinates whose change is the *original evaluated multiplier*.
Consequently reciprocal-Green weights with the proved inverse multiplier
law give the same norm for every vector in the genuine O(D) fibre, not just
for the canonical section.  No chosen scalar substitute or assumed
coordinate compatibility enters.

The global geometric overlap common-refinement and the analytic Green
covariance are independent inputs to the full line-metric descent; this
file proves the exact algebraic dual-coefficient cancellation.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules

namespace ArithCoh.RelativeCanonical

variable {X : Scheme.{0}} (I : X.IdealSheafData)
  (U : X.affineOpens) (t₁ t₂ : Γ(X, U.1))
  (ht₁ : t₁ ∈ nonZeroDivisors Γ(X, U.1))
  (ht₂ : t₂ ∈ nonZeroDivisors Γ(X, U.1))
  (h₁ : I.ideal U = Ideal.span {t₁})
  (h₂ : I.ideal U = Ideal.span {t₂})
  (p : Spec (CommRingCat.of ℂ) ⟶ X)
  (hp : Set.range p ⊆ (U.1 : Set X))

/-- On the actual original dual point fibre, changing a Cartier equation
t₂ = u t₁ multiplies the dual coordinate by the same original scheme-valued
evaluation u(p).  This is derived from the already proved frame-independent
duality pairing, not imposed as an arbitrary transition on scalar lines. -/
theorem cartierGeometricPointDualCoordinates_change
    (u : Γ(X, U.1)) (hu : t₂ = u * t₁)
    (v : GeometricComplexPointFibre (dual I.toModules) p) :
    cartierGeometricPointDualCoordinates I U t₂ ht₂ h₂ p hp v =
      cartierPointEquationEvaluation U p hp u *
        cartierGeometricPointDualCoordinates I U t₁ ht₁ h₁ p hp v := by
  let e₂ := geometricComplexPointSection I.toModules p U.1 hp
    (I.regularEquationSection U t₂ h₂)
  have he₂ : cartierGeometricPointCoordinates I U t₂ ht₂ h₂ p hp e₂ = 1 :=
    cartierGeometricPointCoordinates_section I p U t₂ ht₂ h₂ hp
  have hc := cartierGeometricPointCoordinates_change I U
    t₁ t₂ ht₁ ht₂ h₁ h₂ p hp u hu e₂
  have hduality := geometricComplexPointDualComparisonOfFrame_independent
    I.toModules p U.1
    (cartierPointLift U p hp) (cartierPointLift_fac U p hp) hp
    (I.regularEquationSection U t₁ h₁)
    (I.isFrameOn_regularEquationSection U ht₁ h₁)
    (cartierPointLift U p hp) (cartierPointLift_fac U p hp)
    (I.regularEquationSection U t₂ h₂)
    (I.isFrameOn_regularEquationSection U ht₂ h₂)
  have hv := congrArg
    (fun f : GeometricComplexPointFibre (dual I.toModules) p ≃ₗ[ℂ]
       Module.Dual ℂ (GeometricComplexPointFibre I.toModules p) => f v e₂)
    hduality
  rw [geometricComplexPointDualComparisonOfFrame_apply,
    geometricComplexPointDualComparisonOfFrame_apply] at hv
  change
    cartierGeometricPointCoordinates I U t₁ ht₁ h₁ p hp e₂ *
      cartierGeometricPointDualCoordinates I U t₁ ht₁ h₁ p hp v =
    cartierGeometricPointCoordinates I U t₂ ht₂ h₂ p hp e₂ *
      cartierGeometricPointDualCoordinates I U t₂ ht₂ h₂ p hp v at hv
  rw [he₂, mul_one] at hc
  rw [hc, he₂, one_mul] at hv
  exact hv.symm

/-- The resulting dual Hermitian norm is INDEPENDENT of the regular
Cartier equation on the actual O(D) point fibre.  Analytic Green
coefficient covariance H₂ = H₁ / |u(p)| cancels the exact algebraic
dual-coordinate multiplier.  The positivity of H₂ forces |u(p)| ≠ 0. -/
theorem cartierGeometricPointDualNorm_change
    (u : Γ(X, U.1)) (hu : t₂ = u * t₁)
    (H₁ H₂ : ℝ) (hH₂ : 0 < H₂)
    (hWeight : H₂ = H₁ / ‖cartierPointEquationEvaluation U p hp u‖)
    (v : GeometricComplexPointFibre (dual I.toModules) p) :
    ‖cartierGeometricPointDualCoordinates I U t₁ ht₁ h₁ p hp v‖ * H₁ =
      ‖cartierGeometricPointDualCoordinates I U t₂ ht₂ h₂ p hp v‖ * H₂ := by
  have huNZ : ‖cartierPointEquationEvaluation U p hp u‖ ≠ 0 := by
    intro he
    have hzero : H₂ = 0 := by rw [hWeight, he, div_zero]
    exact (ne_of_gt hH₂) hzero
  rw [cartierGeometricPointDualCoordinates_change I U t₁ t₂
    ht₁ ht₂ h₁ h₂ p hp u hu v, norm_mul, hWeight]
  field_simp
  ring

end ArithCoh.RelativeCanonical
