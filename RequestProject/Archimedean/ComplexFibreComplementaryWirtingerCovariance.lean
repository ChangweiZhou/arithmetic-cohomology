module

public import RequestProject.Archimedean.ChartComplementaryWirtingerCovariance
public import RequestProject.Archimedean.ComplexFibreWirtingerCovariance

/-!
# Complementary Wirtinger covariance in the actual complex-fibre charts

The coordinate change is the literal transition of two fixed global charts.
Its complex derivative gives the coefficient of the pullback of `t dz`.
Analyticity of that actual transition, already proved on its full source,
also gives analyticity of its derivative. Thus the complementary Dolbeault
differential transforms by the real derivative of the same coordinate change.

All three statements retain the genuine transition-source condition and the
existing complex-rational-point topology. The differential statements require
only real differentiability of the coefficient at the target point, besides
smooth relative dimension one of the actual generic-fibre morphism.
These are scalar complementary forms; an analytification of the coefficient
line and its frame transitions is a separate construction.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The weighted coefficient is the literal pullback of the complementary
one-form along the real derivative of the actual fixed-chart transition. -/
theorem complexFibreGlobalChartAt_transition_form10
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (t : ℂ → ℂ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    z ∈ T.source →
      (form10 (t (T z))).comp (fderiv ℝ T z) =
        form10 (t (T z) * deriv T z) := by
  letI := complexRationalPointTopology C σ
  dsimp only
  intro hz
  have hT := complexFibreGlobalChartAt_transition_hasDerivAt C σ hSmooth p q z hz
  rw [hT.complexToReal_fderiv.fderiv]
  exact form10_comp_complex_smul _ _

/-- Differentiating the actual complementary pullback coefficient introduces
the conjugate derivative factor. Holomorphicity of the derivative factor
itself is supplied by full-source analyticity of the actual transition. -/
theorem complexFibreGlobalChartAt_transition_localDbar_mul_deriv
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (t : ℂ → ℂ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    z ∈ T.source → DifferentiableAt ℝ t (T z) →
      localDbar (fun w => t (T w) * deriv T w) z =
        localDbar t (T z) * star (deriv T z) * deriv T z := by
  letI := complexRationalPointTopology C σ
  dsimp only
  intro hz ht
  exact localDbar_comp_mul_deriv_of_analyticAt ht
    ((complexFibreGlobalChartAt_transition_analyticOnNhd C σ hSmooth p q) z hz)

/-- The complementary Dolbeault two-form is pulled back by the actual real
transition derivative, retaining the established `dbarz ∧ dz` convention. -/
theorem complexFibreGlobalChartAt_transition_localDbarComplementary
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (t : ℂ → ℂ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    z ∈ T.source → DifferentiableAt ℝ t (T z) →
      localDbarComplementary (fun w => t (T w) * deriv T w) z =
        (localDbarComplementary t (T z)).compContinuousLinearMap (fderiv ℝ T z) := by
  letI := complexRationalPointTopology C σ
  dsimp only
  intro hz ht
  exact localDbarComplementary_comp_mul_deriv_of_analyticAt ht
    ((complexFibreGlobalChartAt_transition_analyticOnNhd C σ hSmooth p q) z hz)

end ArithCoh.Archimedean
