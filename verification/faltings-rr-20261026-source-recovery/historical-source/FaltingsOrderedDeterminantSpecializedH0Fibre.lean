import FaltingsOrderedDeterminantTensorPointFibre
import FaltingsOrderedQuotientSpecializedFibre

/-!
# The actual ordered carrier and the specialized quotient H0 determinant

The constant factor remains the original pointLambda(E), including inverse
H1. The quotient factor is transported through the original beta and actual
inclusion-normalized specialization, then through the actual exterior map.
This is an algebraic carrier/fibre identification, not a relative-cohomology,
metric, theta, or arithmetic Riemann--Roch theorem.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.OrderedFamily ArithCoh.Archimedean.ComplexPointInsertion
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (r : ℕ)
  (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ r).left)
  (hb : b ≫ (orderedParameters C σ r).hom = 𝟙 _)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)

local instance orderedDeterminantSpecializedHasExt : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ))
      AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))

/-- The full genuine ordered-carrier point fibre, with the original constant
line and the dual degree-r exterior of H0 of the literal specialized quotient. -/
def orderedInsertionDeterminantSpecializedH0Equiv :
    orderedInsertionDeterminantGeometricPointFibre C σ r E b hSmooth hE ≃ₗ[ℂ]
      (pointLambda C σ E ⊗[ℂ]
        Module.Dual ℂ (⋀[ℂ]^r
          (pointH C σ (orderedSpecializedPointQuotient C σ r b hb E) 0))) :=
  (orderedInsertionDeterminantPointEquiv C σ r E b hb hSmooth hE).trans
    (TensorProduct.congr (LinearEquiv.refl ℂ (pointLambda C σ E))
      (actualExteriorEquiv r
        (orderedQuotientSpecializedH0Equiv C σ r b hb hSmooth E hE)).symm.dualMap)

/-- The exact pure-section normalization after original-beta specialization.
The constant factor has not been canceled against either H0 or H1. -/
theorem orderedInsertionDeterminantSpecializedH0Equiv_tensorSection
    (x : GeometricComplexPointFibre (orderedConstantPointLambda C σ r E) b)
    (y : orderedInverseDeterminantGeometricPointFibre C σ hSmooth r E hE b) :
    orderedInsertionDeterminantSpecializedH0Equiv C σ r b hb hSmooth E hE
      (orderedInsertionDeterminantPointTensorSection C σ r E b hSmooth hE x y) =
      orderedConstantPointLambdaPointEquiv C σ r E b hb x ⊗ₜ[ℂ]
        orderedInverseDeterminantSpecializedH0Equiv C σ r b hb hSmooth E hE y := by
  change (TensorProduct.congr (LinearEquiv.refl ℂ (pointLambda C σ E))
    (actualExteriorEquiv r
      (orderedQuotientSpecializedH0Equiv C σ r b hb hSmooth E hE)).symm.dualMap)
    (orderedInsertionDeterminantPointEquiv C σ r E b hb hSmooth hE
      (orderedInsertionDeterminantPointTensorSection C σ r E b hSmooth hE x y)) = _
  exact congrArg
    (TensorProduct.congr (LinearEquiv.refl ℂ (pointLambda C σ E))
      (actualExteriorEquiv r
        (orderedQuotientSpecializedH0Equiv C σ r b hb hSmooth E hE)).symm.dualMap)
    (orderedInsertionDeterminantPointEquiv_tensorSection C σ r E b hb hSmooth hE x y)

end ArithCoh.Archimedean.ThetaFamily
