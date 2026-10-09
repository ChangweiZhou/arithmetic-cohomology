module

public import RequestProject.Archimedean.ComplexFibreIntegratedFiniteWeakH1
public import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Smooth representatives of the finite weak degree-one quotient

The original smooth form embedding is dense. Its image in the proved finite
weak quotient is a linear subspace and hence closed, so it is all of that
quotient. This proves existence of smooth representatives of weak classes;
it does not identify smooth exactness with weak exactness.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

/-- A dense linear map surjects onto every finite-dimensional closed quotient. -/
theorem dense_linear_surjective_finite_quotient
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [AddCommGroup V] [Module ℂ V]
    (B : Submodule ℂ E) (hB : IsClosed (B : Set E))
    [FiniteDimensional ℂ (E ⧸ B)] (f : V →ₗ[ℂ] E) (hf : DenseRange f) :
    Function.Surjective (B.mkQ.comp f) := by
  letI : IsClosed (B : Set E) := hB
  have hd : DenseRange (B.mkQ.comp f) :=
    (Submodule.mkQ_surjective B).denseRange.comp hf continuous_quot_mk
  have hc : IsClosed (Set.range (B.mkQ.comp f)) :=
    (LinearMap.range (B.mkQ.comp f)).closed_of_finiteDimensional
  intro q
  have hq := hd q
  rwa [hc.closure_eq] at hq

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance weakH1SmoothRepresentativePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The literal weak class of an original smooth form. -/
def complexFibreSmoothFormToWeakH1 :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ →ₗ[ℂ]
      ComplexFibreIntegratedWeakL2H1 C σ hSmooth L P A H :=
  (LinearMap.range
    (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H).toLinearMap).mkQ.comp
      (complexFibreSmoothFormToL2 C σ hSmooth L P H)

/-- Every weak L² degree-one class has an original smooth form representative. -/
theorem complexFibreSmoothFormToWeakH1_surjective :
    Function.Surjective (complexFibreSmoothFormToWeakH1 C σ hSmooth L P A H) := by
  let B : Submodule ℂ (ComplexFibreFormL2 C σ hSmooth L P H) :=
    LinearMap.range (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H).toLinearMap
  have hfinite : FiniteDimensional ℂ (ComplexFibreFormL2 C σ hSmooth L P H ⧸ B) :=
    complexFibreIntegratedWeakL2H1_finiteDimensional C σ hSmooth L P A H
  change Function.Surjective (B.mkQ.comp (complexFibreSmoothFormToL2 C σ hSmooth L P H))
  exact @dense_linear_surjective_finite_quotient
    (ComplexFibreFormL2 C σ hSmooth L P H)
    (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    inferInstance inferInstance inferInstance inferInstance B
    (complexFibreIntegratedGlobalGraphDerivative_isClosed_range C σ hSmooth L P A H)
    hfinite (complexFibreSmoothFormToL2 C σ hSmooth L P H)
    (complexFibreSmoothFormToL2_denseRange C σ hSmooth L P H)

end ArithCoh.Archimedean
