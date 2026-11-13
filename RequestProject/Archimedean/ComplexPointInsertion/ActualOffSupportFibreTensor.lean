import RequestProject.Archimedean.ComplexPointInsertion.ActualCrossFibreEquivalence
import RequestProject.RelativeCanonical.SectionCartierDualOffPole

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion.ActualOffSupportFibreTensor
open PointPair ActualSupportedQuotientSwap ActualCrossFibreCompatibility
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [IsSeparated (complexFibreMap C σ)] [SmoothOfRelativeDimension 1 (complexFibreMap C σ)]
  (p q : ComplexRationalPoint C σ) (hne : p ≠ q)
  (N : (complexFibre C σ).Modules)

/-- The tensor coordinate uses only the actual ideal inclusion, independently
of the original twist inclusion or any metric on the twist. -/
def tensorCoordinate :
    GeometricComplexPointFibre q.val.ker.toModules p.val ⊗[ℂ]
      GeometricComplexPointFibre N p.val ≃ₗ[ℂ] GeometricComplexPointFibre N p.val :=
  (TensorProduct.congr
    (sectionCartierOffPoleInclusionEquiv (complexFibreMap C σ) q.val p.val
      q.property p.property (point_val_ne C σ p q hne))
    (LinearEquiv.refl ℂ _)).trans (TensorProduct.lid ℂ _)

/-- The off-support tensor identification is characterized by the original
ideal inclusion and the original twist inclusion. -/
def fibreTensorEquiv :
    GeometricComplexPointFibre q.val.ker.toModules p.val ⊗[ℂ]
      GeometricComplexPointFibre N p.val ≃ₗ[ℂ]
        GeometricComplexPointFibre (middle C σ q N) p.val :=
  (tensorCoordinate C σ p q hne N).trans (fibreCrossEquiv C σ p q hne N).symm

theorem fibreTensorEquiv_inclusion
    (a : GeometricComplexPointFibre q.val.ker.toModules p.val)
    (b : GeometricComplexPointFibre N p.val) :
    fibreCrossMap C σ p q N (fibreTensorEquiv C σ p q hne N (a ⊗ₜ[ℂ] b)) =
      cartierGeometricPointInclusion q.val.ker p.val a • b := by
  rw [← fibreCrossEquiv_apply C σ p q hne N]
  change (fibreCrossEquiv C σ p q hne N)
    ((fibreCrossEquiv C σ p q hne N).symm
      ((tensorCoordinate C σ p q hne N) (a ⊗ₜ[ℂ] b))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Pulling back a twisted vector through the tensor identification and then
contracting the ideal coordinate recovers the literal original inclusion. -/
theorem tensorCoordinate_inverse
    (x : GeometricComplexPointFibre (middle C σ q N) p.val) :
    tensorCoordinate C σ p q hne N ((fibreTensorEquiv C σ p q hne N).symm x) =
      fibreCrossMap C σ p q N x := by
  change (tensorCoordinate C σ p q hne N)
    ((tensorCoordinate C σ p q hne N).symm
      (fibreCrossEquiv C σ p q hne N x)) = _
  rw [LinearEquiv.apply_symm_apply, fibreCrossEquiv_apply]

end ArithCoh.Archimedean.ComplexPointInsertion.ActualOffSupportFibreTensor
