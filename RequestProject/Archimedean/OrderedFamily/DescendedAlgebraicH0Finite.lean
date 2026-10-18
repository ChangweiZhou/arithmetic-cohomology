module

public import RequestProject.Archimedean.ComplexFibreAlgebraicLineEvaluationInjective
public import RequestProject.Archimedean.ComplexFibreFiniteHolomorphicH0

/-!
# Finite actual algebraic sections of the descended anchor

The existing actual evaluation injection and finite Dolbeault kernel give
finiteness of the literal algebraic section space. The auxiliary partition,
positive area density and line metric are all constructed from the original
locally rank-one coefficient. They are not hypotheses of the result.
This result is for complexLine L; no arbitrary complex-fibre descent is claimed.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.OrderedFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

/-- Actual algebraic sections inject into the already constructed smooth kernel.
This specializes the existing open evaluation injectivity and top agreement. -/
theorem descendedAlgebraicH0_kernel_injective (hL : LocallyRankOne L) :
    Function.Injective (complexFibreAlgebraicLineToDbarKernel C σ L hSmooth) := by
  intro s t h
  apply complexFibreOpenAlgebraicLineEvaluation_injective C σ hSmooth L hL ⊤
  apply (complexFibreHolomorphicLineSheaf_topEquiv C σ hSmooth L).injective
  apply Subtype.ext
  exact (complexFibreAlgebraicLineSheafEvaluation_top_agrees C σ hSmooth L s).trans
    ((congrArg Subtype.val h).trans
      (complexFibreAlgebraicLineSheafEvaluation_top_agrees C σ hSmooth L t).symm)

include hSmooth in
/-- Finiteness of the actual algebraic section carrier, derived without supplied
area, metric, GAGA equivalence, dimension or cohomology-vanishing assumptions. -/
theorem descendedAlgebraicH0_finite (hL : LocallyRankOne L) :
    FiniteDimensional ℂ (ComplexFibreAlgebraicLineSection C σ L) := by
  let P := complexFibreFiniteFramePartition C σ hSmooth L hL
  let A := complexFibreSmoothAreaDensity C σ hSmooth L hL
  let H := complexFibreSmoothLineCoefficientMetric C σ hSmooth L hL
  letI := complexFibreGlobalLineDbar_kernel_finiteDimensional C σ hSmooth L P A H
  exact FiniteDimensional.of_injective (K := ℂ)
    (V₂ := LinearMap.ker (complexFibreGlobalLineDbar C σ hSmooth L))
    (complexFibreAlgebraicLineToDbarKernel C σ L hSmooth)
    (descendedAlgebraicH0_kernel_injective C σ hSmooth L hL)

end ArithCoh.Archimedean.OrderedFamily
