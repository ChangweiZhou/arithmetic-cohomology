module

public import RequestProject.Archimedean.ComplexFibreChartJacobian

/-! New complex-valued integration for the original curve transitions.
The actual derivative/Jacobian proves both Bochner change of variables and
integrability equivalence on every measurable overlap subset. This narrow
producer needs no partition, metric, or supplied integral identity.
Fresh Lean validation required, 2026-10-10. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance chartComplexJacobianPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The same actual real Jacobian acts on complex-valued integrands. -/
theorem complexFibreFrameTransition_complex_integral_image
    (i j : ComplexFibreLineFrameChartIndex C σ L) (s : Set ℂ)
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) (g : ℂ → ℂ) :
    (∫ z in ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)) '' s, g z) =
      ∫ z in s, (Complex.normSq (deriv
        ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) : ℂ) *
        g (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
  let T := (complexFibreLineFrameChart C σ hSmooth L i).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j)
  have hf : ∀ z ∈ s, HasFDerivWithinAt T (deriv T z • (1 : ℂ →L[ℝ] ℂ)) s z :=
    fun z hz => (complexFibreFrameTransition_hasDerivAt C σ hSmooth L i j
      (hsub hz)).complexToReal_fderiv.hasFDerivWithinAt
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hs hf
    (T.injOn.mono hsub) g
  simpa only [complexScalar_real_det, abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.real_smul] using h

theorem complexFibreFrameTransition_complex_integrable_image_iff
    (i j : ComplexFibreLineFrameChartIndex C σ L) (s : Set ℂ)
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) (g : ℂ → ℂ) :
    IntegrableOn g (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)) '' s) ↔
      IntegrableOn (fun z => (Complex.normSq (deriv
        ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) : ℂ) *
        g (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z)) s := by
  let T := (complexFibreLineFrameChart C σ hSmooth L i).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j)
  have hf : ∀ z ∈ s, HasFDerivWithinAt T (deriv T z • (1 : ℂ →L[ℝ] ℂ)) s z :=
    fun z hz => (complexFibreFrameTransition_hasDerivAt C σ hSmooth L i j
      (hsub hz)).complexToReal_fderiv.hasFDerivWithinAt
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hf
    (T.injOn.mono hsub) g
  simpa only [complexScalar_real_det, abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.real_smul] using h

end ArithCoh.Archimedean
