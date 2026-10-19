import RequestProject.Archimedean.ComplexPointInsertion.ActualOffSupportFibreTensor
import RequestProject.Archimedean.ComplexPointInsertion.CoreWeightedHermitian
import RequestProject.RelativeCanonical.SectionCartierOffPoleGreenIdealNorm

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
  (cN : InnerProductSpace.Core ℂ (GeometricComplexPointFibre N p.val))
  (g : ℝ) (hg : 0 < g)

/-- Genuine tensor Hermitian structure: the ideal's canonical inclusion
coordinate has reciprocal Green weight, and the second factor keeps its
original Hermitian metric. The twist cross map does not occur here. -/
def tensorGreenCore : InnerProductSpace.Core ℂ
    (GeometricComplexPointFibre q.val.ker.toModules p.val ⊗[ℂ]
      GeometricComplexPointFibre N p.val) :=
  coreWeightedHermitian (tensorCoordinate C σ p q hne N) cN g hg

/-- The divisor-induced metric is the pullback of the independently constructed
tensor metric through the actual inclusion-preserving tensor identification. -/
def twistGreenCore : InnerProductSpace.Core ℂ
    (GeometricComplexPointFibre (middle C σ q N) p.val) :=
  coreWeightedHermitian
    ((fibreTensorEquiv C σ p q hne N).symm.trans (tensorCoordinate C σ p q hne N)) cN g hg

/-- Literal equality of inner products certifies the tensor-metric transport. -/
theorem twistGreenCore_inner (x y : GeometricComplexPointFibre (middle C σ q N) p.val) :
    (twistGreenCore C σ p q hne N cN g hg).inner x y =
      (tensorGreenCore C σ p q hne N cN g hg).inner
        ((fibreTensorEquiv C σ p q hne N).symm x)
        ((fibreTensorEquiv C σ p q hne N).symm y) := rfl

/-- The divisor-induced twist metric evaluated through the original insertion. -/
theorem twistGreenCore_norm (x : GeometricComplexPointFibre (middle C σ q N) p.val) :
    coreNorm (twistGreenCore C σ p q hne N cN g hg) x =
      coreNorm cN (fibreCrossMap C σ p q N x) / g := by
  rw [twistGreenCore, coreWeightedHermitian_norm]
  change coreNorm cN (tensorCoordinate C σ p q hne N
    ((fibreTensorEquiv C σ p q hne N).symm x)) / g = _
  rw [tensorCoordinate_inverse]

end ArithCoh.Archimedean.ComplexPointInsertion.ActualOffSupportFibreTensor
