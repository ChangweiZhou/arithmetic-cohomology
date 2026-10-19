import RequestProject.Archimedean.ComplexPointInsertion.PointImageNormCompatibility
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionMapEquations
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointNormTransport
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointSwapTransport

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion.RawPointImageNormCompatibility

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)

variable (hN : LocallyRankOne N)
  [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]

/-- The actual image insertion inherits the canonical geometric-fibre norm formula. -/
theorem rawPointImageInsertion_downNorm
    (ν : pointLambda C σ N → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) b, ν (z • b) = ‖z‖ * ν b)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v)
    (hκpos : ∀ v, v ≠ 0 → 0 < κ v)
    (a : pointLambda C σ (twistDown p.val N))
    (u : TopExterior (pointH C σ (restrictQuot p.val N) 0)) :
    letI := pointTwist_H0_finite C σ p N hN
    letI := pointTwist_H1_finite C σ p N hN
    letI := supportedH0PointFibre_finite (complexFibreMap C σ) p.val p.property N hN
    ν (imageFiveTermInsertion
      (A₀ := pointH C σ (twistDown p.val N) 0) (B₀ := pointH C σ N 0)
      (Q := pointH C σ (restrictQuot p.val N) 0)
      (A₁ := pointH C σ (twistDown p.val N) 1) (B₁ := pointH C σ N 1)
      (pointInclusion C σ p N 0) (pointRestriction C σ p N 0)
      (pointConnecting C σ p N hN) (pointInclusion C σ p N 1)
      (pointInclusion_zero_injective C σ p N hN)
      (pointInclusion_restriction_exact C σ p N hN 0)
      (pointRestriction_connecting_exact C σ p N hN)
      (pointConnecting_inclusion_exact C σ p N hN)
      (pointInclusion_one_surjective C σ p N hN) (a ⊗ₜ[ℂ] u)) =
      pointDownNorm C σ p N hN ν κ a * κ (pointQuotientDetFibreEquiv C σ p N hN u) := by
  letI := pointTwist_H0_finite C σ p N hN
  letI := pointTwist_H1_finite C σ p N hN
  letI := supportedH0PointFibre_finite (complexFibreMap C σ) p.val p.property N hN
  have H := PointImageNormCompatibility.pointImageInsertion_downNorm
    C σ p N hN ν κ hν hκ hκpos a u
  simpa only [PointPair.pointImageInsertion_eq_formula C σ p N hN] using H

end ArithCoh.Archimedean.ComplexPointInsertion.RawPointImageNormCompatibility
