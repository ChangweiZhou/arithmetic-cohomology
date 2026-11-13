import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionImageNormalization
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointNormTransport
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointSwapTransport

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion.PointImageNormCompatibility

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)

variable (hN : LocallyRankOne N)
  [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]

/-- The actual image insertion inherits the canonical geometric-fibre norm formula. -/
theorem pointImageInsertion_downNorm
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
    ν (PointPair.pointImageInsertion C σ p N hN (a ⊗ₜ[ℂ] u)) =
      pointDownNorm C σ p N hN ν κ a * κ (pointQuotientDetFibreEquiv C σ p N hN u) := by
  letI := pointTwist_H0_finite C σ p N hN
  letI := pointTwist_H1_finite C σ p N hN
  letI := supportedH0PointFibre_finite (complexFibreMap C σ) p.val p.property N hN
  rw [PointPair.pointImageInsertion_eq]
  rw [← complexPointGeometricInsertion_tmul C σ p N hN a u]
  exact pointDownNorm_isometry C σ p N hN ν κ hν hκ hκpos a
    (pointQuotientDetFibreEquiv C σ p N hN u)

end ArithCoh.Archimedean.ComplexPointInsertion.PointImageNormCompatibility
