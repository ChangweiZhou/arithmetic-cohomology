module

public import RequestProject.Archimedean.ComplexFibreAlgebraicAnalyticCohomology
public import RequestProject.Archimedean.ComplexFibreAlgebraicLineEvaluationInjective
public import RequestProject.SheafCohomology.ContinuousPullbackNaturality

/-!
# The actual degree-zero comparison is injective

The genuine Ext-defined comparison computes as actual algebraic section
 evaluation. Proved point detection on smooth affine subopens and local
rank-one frames then give injectivity, without a GAGA hypothesis.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.Geom ArithCoh.SheafCoh ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance algebraicAnalyticH0PointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The actual derived degree-zero comparison evaluates the literal algebraic
section on the inverse image of its own open. -/
theorem complexFibreAlgebraicAnalyticCohomologyMap_degree_zero
    (U : (complexFibre C σ).Opens) (x : (modAb (complexLine C σ L)).H' 0 U) :
    H0AddEquiv (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L)
      (complexFibreAlgebraicOpenPreimage C σ U)
      (complexFibreAlgebraicAnalyticCohomologyMap C σ hSmooth L 0 U x) =
    complexFibreOpenAlgebraicLineEvaluation C σ hSmooth L U
      (H0AddEquiv (modAb (complexLine C σ L)) U x) :=
  continuousSheafCohomologyMap_degree_zero (complexFibreAnalytificationMap C σ)
    (modAb (complexLine C σ L))
    (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L)
    (complexFibreAlgebraicLineSheafEvaluation C σ hSmooth L) U x

/-- Injectivity follows from actual smooth affine point detection and sheaf
separation, not from a supplied algebraic/analytic comparison isomorphism. -/
theorem complexFibreAlgebraicAnalyticH0Map_injective
    (hL : LocallyRankOne L) (U : (complexFibre C σ).Opens) :
    Function.Injective (complexFibreAlgebraicAnalyticCohomologyMap C σ hSmooth L 0 U) := by
  intro x y h
  apply (H0AddEquiv (modAb (complexLine C σ L)) U).injective
  apply complexFibreOpenAlgebraicLineEvaluation_injective C σ hSmooth L hL U
  rw [← complexFibreAlgebraicAnalyticCohomologyMap_degree_zero,
    ← complexFibreAlgebraicAnalyticCohomologyMap_degree_zero, h]

/-- The global algebraic-to-holomorphic degree-zero map is genuinely injective. -/
theorem complexFibreGlobalAlgebraicAnalyticH0Map_injective
    (hL : LocallyRankOne L) :
    Function.Injective (complexFibreGlobalAlgebraicAnalyticCohomologyMap C σ hSmooth L 0) :=
  complexFibreAlgebraicAnalyticH0Map_injective C σ hSmooth L hL ⊤

/-- The induced map into degree-zero homology of the actual Dolbeault complex
is injective under the same geometric hypotheses. Surjectivity is not asserted. -/
theorem complexFibreAlgebraicToDolbeaultH0_injective
    (hL : LocallyRankOne L) :
    Function.Injective (complexFibreAlgebraicToDolbeaultH0 C σ hSmooth L) := by
  intro x y h
  apply complexFibreGlobalAlgebraicAnalyticH0Map_injective C σ hSmooth L hL
  have he := congrArg (complexFibreLineDolbeaultH0LinearEquivSheafH0 C σ hSmooth L) h
  simpa only [complexFibreAlgebraicToDolbeaultH0_realization] using he

/-- The original complex-linear algebraic section realization in the actual
Dolbeault kernel is injective for the genuine locally rank-one coefficient. -/
theorem complexFibreAlgebraicLineToDbarKernel_injective
    (hL : LocallyRankOne L) :
    Function.Injective (complexFibreAlgebraicLineToDbarKernel C σ L hSmooth) := by
  intro s t h
  apply complexFibreOpenAlgebraicLineEvaluation_injective C σ hSmooth L hL ⊤
  apply (complexFibreHolomorphicLineSheaf_topEquiv C σ hSmooth L).injective
  apply Subtype.ext
  exact (complexFibreAlgebraicLineSheafEvaluation_top_agrees C σ hSmooth L s).trans
    ((congrArg Subtype.val h).trans
      (complexFibreAlgebraicLineSheafEvaluation_top_agrees C σ hSmooth L t).symm)

end ArithCoh.Archimedean
