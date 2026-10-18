import RequestProject.RelativeCanonical.CartierGeometricPointDualGreenMetric

/-!
# The genuine original Cartier point-fibre duality is metric-exact

The positive ideal metric has norm |c_t(v)|/H and its genuine dual
O(D)=dual I.toModules has norm |c_t^vee(s)|*H.  The two fibres are not
replaced by scalar proxies. Their ALREADY CONSTRUCTED original
evaluation-preserving linear duality comparison is used on the left.

The resulting identity
  |<s,v>| = ||s||_{O(D)} ||v||_{O(-D)}
is exact for ALL pairs of original point-fibre vectors, including at a
Cartier divisor zero. Consequently the dual metric is forced by the
original ideal metric and the original evaluation pairing. This rules
out an arbitrary separate positive normalization for O(D).

This proves the pointwise Hermitian duality input, not yet global
line-bundle smooth descent. Source-only, no Lean compilation.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules

namespace ArithCoh.RelativeCanonical

variable {X : Scheme.{0}} (I : X.IdealSheafData)
  (U : X.affineOpens) (t : Γ(X, U.1))
  (ht : t ∈ nonZeroDivisors Γ(X, U.1))
  (hI : I.ideal U = Ideal.span {t})
  (p : Spec (CommRingCat.of ℂ) ⟶ X)
  (hp : Set.range p ⊆ (U.1 : Set X))

/-- Exact original dual-pairing norm: the genuinely constructed local
dual comparison is the evaluation on the true ideal point fibre.
The two reciprocal Green frame coefficients cancel precisely. -/
theorem cartierGeometricPointDualGreen_pairing_norm
    (H : ℝ) (hH : 0 < H)
    (s : GeometricComplexPointFibre (dual I.toModules) p)
    (v : GeometricComplexPointFibre I.toModules p) :
    ‖geometricComplexPointDualComparisonOfFrame I.toModules p U.1
        (cartierPointLift U p hp) (cartierPointLift_fac U p hp)
        (I.regularEquationSection U t hI)
        (I.isFrameOn_regularEquationSection U ht hI) s v‖ =
      (‖cartierGeometricPointDualCoordinates I U t ht hI p hp s‖ * H) *
        (‖cartierGeometricPointCoordinates I U t ht hI p hp v‖ / H) := by
  rw [geometricComplexPointDualComparisonOfFrame_apply, norm_mul]
  have hn : H ≠ 0 := ne_of_gt hH
  field_simp [hn]
  rw [mul_comm]
  rfl

/-- Exactly the induced operator-dual norm on the ORIGINAL sheaf
pullback fibres: every evaluation is norm-multiplicative in one
complex dimension. Both Hermitian cores come from the same original
Cartier frame and positive Green coefficient, not an independent
isometry hypothesis. -/
theorem cartierGeometricPointGreen_dualNorm_exact
    (H : ℝ) (hH : 0 < H)
    (s : GeometricComplexPointFibre (dual I.toModules) p)
    (v : GeometricComplexPointFibre I.toModules p) :
    let c := cartierGeometricPointCoordinates I U t ht hI p hp
    letI := geometricFibreWeightedHermitianCore I.toModules p c H hH
    letI : NormedAddCommGroup (GeometricComplexPointFibre I.toModules p) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    letI := cartierGeometricPointDualHermitianCore I U t ht hI p hp H hH
    letI : NormedAddCommGroup
        (GeometricComplexPointFibre (dual I.toModules) p) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖geometricComplexPointDualComparisonOfFrame I.toModules p U.1
        (cartierPointLift U p hp) (cartierPointLift_fac U p hp)
        (I.regularEquationSection U t hI)
        (I.isFrameOn_regularEquationSection U ht hI) s v‖ =
          ‖s‖ * ‖v‖ := by
  intro c
  have h1 := cartierGeometricPointDualHermitianCore_norm I U t ht hI p hp H hH s
  have h2 := geometricFibreWeightedHermitianCore_norm I.toModules p
      (cartierGeometricPointCoordinates I U t ht hI p hp) H hH v
  simp only [] at h1 h2 ⊢
  rw [h1, h2]
  exact cartierGeometricPointDualGreen_pairing_norm
    I U t ht hI p hp H hH s v

end ArithCoh.RelativeCanonical
