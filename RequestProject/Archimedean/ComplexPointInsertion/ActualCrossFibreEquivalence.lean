import RequestProject.Archimedean.ComplexPointInsertion.ActualCrossFibreCompatibility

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

/-- The original off-support inclusion, as an equivalence on actual fibre sections. -/
def fibreCrossEquiv : GeometricComplexPointFibre (middle C σ q N) p.val ≃ₗ[ℂ]
    GeometricComplexPointFibre N p.val :=
  (pointQuotientH0FibreEquiv C σ p (middle C σ q N)).symm.trans
    ((ActualQuotientExteriorSwap.crossH0 C σ p q hne N).trans
      (pointQuotientH0FibreEquiv C σ p N))

/-- Its forward map is literally the original pulled-back insertion. -/
theorem fibreCrossEquiv_apply
    (x : GeometricComplexPointFibre (middle C σ q N) p.val) :
    fibreCrossEquiv C σ p q hne N x = fibreCrossMap C σ p q N x := by
  change pointQuotientH0FibreEquiv C σ p N
    (ActualQuotientExteriorSwap.crossH0 C σ p q hne N
      ((pointQuotientH0FibreEquiv C σ p (middle C σ q N)).symm x)) = _
  rw [crossH0_fibre]
  simp only [LinearEquiv.apply_symm_apply]

end ArithCoh.Archimedean.ComplexPointInsertion.ActualCrossFibreCompatibility
