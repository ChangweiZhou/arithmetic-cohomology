module

public import RequestProject.Archimedean.ComplexFibreIntegratedFullOneHilbertBasis

/-!
# Uniqueness of bounded operators from the actual degree-one Hilbert basis

The new degree-one basis is the ordinary Hilbert basis of the original
integrated form L² completion, constructed from genuine positive Dolbeault
eigenmodes and the independently proved finite harmonic kernel.

If two bounded complex-linear operators agree on every vector of this
actual basis, they agree everywhere: the basis has proved dense linear
span, and both operators are continuous. This is a concrete uniqueness
lemma needed to compare independently constructed heat operators and
bounded spectral functional calculi.

It does not construct a heat semigroup, identify an arbitrary supplied
operator with TT*, or assume a heat trace or a Quillen metric.
The new basis and this consumer are not yet Lean-kernel verified.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance fullOneOperatorUniquenessPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "b" => complexFibreIntegratedFullOneHilbertBasis C σ hSmooth L P A H

/-- Agreeing on each actual positive or harmonic degree-one basis
vector implies equality of bounded operators on all original forms. -/
theorem complexFibreIntegratedFullOneBoundedOperator_ext
    (U V : F →L[ℂ] F)
    (h : ∀ i : ComplexFibreIntegratedFullOneIndex C σ hSmooth L P A H,
      U (b i) = V (b i)) : U = V := by
  have hdense :
      Dense (Submodule.span ℂ (Set.range b) : Set F) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (b).dense_span
  apply ContinuousLinearMap.ext_on hdense
  rintro x ⟨i, rfl⟩
  exact h i

/-- The same uniqueness applies pointwise to two bounded one-parameter
operator families. No semigroup or differential equation is postulated. -/
theorem complexFibreIntegratedFullOneBoundedFamily_ext
    (U V : ℝ → F →L[ℂ] F)
    (h : ∀ t i, U t (b i) = V t (b i)) :
    U = V := by
  funext t
  exact complexFibreIntegratedFullOneBoundedOperator_ext
    C σ hSmooth L P A H (U t) (V t) (h t)

end ArithCoh.Archimedean
