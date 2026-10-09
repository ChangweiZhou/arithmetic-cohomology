module

public import RequestProject.Archimedean.ComplexFibreFrameCoordinateDerivatives
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.RingTheory.Complex
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Actual real Jacobians and chart change of variables

Complex multiplication has real determinant `normSq`. Applying this to the
literal complex derivative of each genuine curve transition identifies its
real Jacobian and proves Lebesgue change of variables on every measurable
subset of the actual overlap.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

theorem complexScalar_real_det (a : ℂ) :
    (a • (1 : ℂ →L[ℝ] ℂ)).det = Complex.normSq a := by
  have hm : (a • (1 : ℂ →L[ℝ] ℂ)).toLinearMap = Algebra.lmul ℝ ℂ a := by
    ext z
    simp
  change LinearMap.det (a • (1 : ℂ →L[ℝ] ℂ)).toLinearMap = Complex.normSq a
  rw [hm]
  exact Algebra.norm_complex_apply a

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance chartJacobianPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

theorem complexFibreFrameTransition_real_jacobian
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    (fderiv ℝ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)) z).det =
      Complex.normSq (deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
  rw [(complexFibreFrameTransition_hasDerivAt C σ hSmooth L i j hz).complexToReal_fderiv.fderiv]
  exact complexScalar_real_det _

theorem complexFibreFrameTransition_integral_image
    (i j : ComplexFibreLineFrameChartIndex C σ L) (s : Set ℂ)
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) (g : ℂ → ℝ) :
    (∫ z in ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)) '' s, g z) =
      ∫ z in s, Complex.normSq (deriv
        ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) *
        g (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
  let T := (complexFibreLineFrameChart C σ hSmooth L i).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j)
  have hf : ∀ z ∈ s, HasFDerivWithinAt T (deriv T z • (1 : ℂ →L[ℝ] ℂ)) s z :=
    fun z hz => (complexFibreFrameTransition_hasDerivAt C σ hSmooth L i j
      (hsub hz)).complexToReal_fderiv.hasFDerivWithinAt
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hs hf
    (T.injOn.mono hsub) g
  simp only [complexScalar_real_det, abs_of_nonneg (Complex.normSq_nonneg _),
    smul_eq_mul] at h
  exact h

theorem complexFibreFrameTransition_integrable_image_iff
    (i j : ComplexFibreLineFrameChartIndex C σ L) (s : Set ℂ)
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) (g : ℂ → ℝ) :
    IntegrableOn g (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)) '' s) ↔
      IntegrableOn (fun z => Complex.normSq (deriv
        ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) *
        g (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z)) s := by
  let T := (complexFibreLineFrameChart C σ hSmooth L i).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j)
  have hf : ∀ z ∈ s, HasFDerivWithinAt T (deriv T z • (1 : ℂ →L[ℝ] ℂ)) s z :=
    fun z hz => (complexFibreFrameTransition_hasDerivAt C σ hSmooth L i j
      (hsub hz)).complexToReal_fderiv.hasFDerivWithinAt
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hf
    (T.injOn.mono hsub) g
  simp only [complexScalar_real_det, abs_of_nonneg (Complex.normSq_nonneg _),
    smul_eq_mul] at h
  exact h

end ArithCoh.Archimedean
