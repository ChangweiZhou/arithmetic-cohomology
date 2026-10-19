import RequestProject.Archimedean.ComplexPointInsertion.ActualQuotientExteriorSwap
import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapCohomology
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorOppositeRows
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionMapEquations

/-! Actual supported quotient exterior comparison. All crossing maps come from
original sheaf maps, and finiteness is derived from supported quotient fibres. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration
open scoped TensorProduct

namespace ArithCoh.Archimedean.ComplexPointInsertion.ActualCrossFibreCompatibility
open PointPair ActualSupportedQuotientSwap

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [hExtX : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ))
      AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (hne : p ≠ q)
  (N : (complexFibre C σ).Modules)

/-- The original inclusion pulled back to the other point, on actual fibre sections. -/
def fibreCrossMap : GeometricComplexPointFibre (middle C σ q N) p.val →ₗ[ℂ]
    GeometricComplexPointFibre N p.val :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
    ((Scheme.Modules.pullback p.val).map (insertionSequence q.val N).f)).hom

/-- Canonical supported H0-to-fibre commutes with the actual cross restriction. -/
theorem crossH0_fibre
    (x : pointH C σ (Q1 C σ p q N) 0) :
    pointQuotientH0FibreEquiv C σ p N
        (ActualQuotientExteriorSwap.crossH0 C σ p q hne N x) =
      fibreCrossMap C σ p q N
        (pointQuotientH0FibreEquiv C σ p (middle C σ q N) x) := by
  exact H0AddEquiv_comp_mk₀ ⊤ x
    ((moduleSheafToAb (complexFibre C σ)).map
      (GenericPairedKernelSwap.crossRestriction p.val q.val N))

end ArithCoh.Archimedean.ComplexPointInsertion.ActualCrossFibreCompatibility
