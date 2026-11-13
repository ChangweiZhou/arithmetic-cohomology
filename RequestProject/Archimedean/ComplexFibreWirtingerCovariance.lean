module

public import RequestProject.Archimedean.ChartWirtingerCovariance
public import RequestProject.Archimedean.ComplexFibreGlobalTransitions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Wirtinger covariance on the actual complex-fibre chart overlaps

The transition is literally the inverse of one fixed global chart followed by
another. Its complex derivative is obtained from the already proved analyticity
on the full transition source. The scalar Wirtinger coefficient therefore gains
the conjugate derivative factor, and its literal real one-form pulls back by the
real derivative of that same transition.

The geometric assumption remains smooth relative dimension one of the actual
generic-fibre map. The statements use the existing complex-rational-point
topology and retain the source-membership and real differentiability hypotheses.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual fixed-chart transition has its complex derivative at every point
of its genuine source, by full-overlap analyticity. -/
theorem complexFibreGlobalChartAt_transition_hasDerivAt
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    z ∈ T.source → HasDerivAt (T : ℂ → ℂ) (deriv T z) z := by
  letI := complexRationalPointTopology C σ
  dsimp only
  intro hz
  exact ((complexFibreGlobalChartAt_transition_analyticOnNhd C σ hSmooth p q)
    z hz).differentiableAt.hasDerivAt

/-- Scalar Wirtinger covariance for the literal transition between the fixed
global charts, with the conjugate of its actual complex derivative. -/
theorem complexFibreGlobalChartAt_transition_localDbar
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (f : ℂ → ℂ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    z ∈ T.source → DifferentiableAt ℝ f (T z) →
      localDbar (f ∘ T) z = localDbar f (T z) * star (deriv T z) := by
  letI := complexRationalPointTopology C σ
  dsimp only
  intro hz hf
  exact localDbar_comp_of_hasDerivAt hf
    (complexFibreGlobalChartAt_transition_hasDerivAt C σ hSmooth p q z hz)

/-- The literal Dolbeault one-form obeys real-linear pullback under the same
actual global-chart transition. -/
theorem complexFibreGlobalChartAt_transition_localDbarForm
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (f : ℂ → ℂ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    z ∈ T.source → DifferentiableAt ℝ f (T z) →
      localDbarForm (f ∘ T) z =
        (localDbarForm f (T z)).comp (fderiv ℝ T z) := by
  letI := complexRationalPointTopology C σ
  dsimp only
  intro hz hf
  exact localDbarForm_comp_of_hasDerivAt hf
    (complexFibreGlobalChartAt_transition_hasDerivAt C σ hSmooth p q z hz)

end ArithCoh.Archimedean

