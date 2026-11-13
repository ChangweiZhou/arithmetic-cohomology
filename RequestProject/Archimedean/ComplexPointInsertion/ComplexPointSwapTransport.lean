import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapCohomology
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointCohomologyInsertion

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
namespace ArithCoh.Archimedean.ComplexPointInsertion

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ))
    AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (hne : p ≠ q) (N : (complexFibre C σ).Modules)

/-- Determinant transport for the actual distinct-point swap with the original
canonical complex scalar action and explicit finite-dimensional cohomology. -/
def complexPointSwapDeterminant
    [FiniteDimensional ℂ (pointH C σ (twistDown p.val (twistDown q.val N)) 0)]
    [FiniteDimensional ℂ (pointH C σ (twistDown p.val (twistDown q.val N)) 1)]
    [FiniteDimensional ℂ (pointH C σ (twistDown q.val (twistDown p.val N)) 0)]
    [FiniteDimensional ℂ (pointH C σ (twistDown q.val (twistDown p.val N)) 1)] :
    pointLambda C σ (twistDown p.val (twistDown q.val N)) ≃ₗ[ℂ]
      pointLambda C σ (twistDown q.val (twistDown p.val N)) :=
  ActualSwapCohomology.swapDeterminant (baseHom (complexFibreMap C σ))
    (complexFibreMap C σ) p.val q.val p.property q.property
    (fun h => hne (Subtype.ext h)) N

end ArithCoh.Archimedean.ComplexPointInsertion
