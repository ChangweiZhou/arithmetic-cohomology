module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrameCoordinateDerivatives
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

open CategoryTheory TopologicalSpace Set MeasureTheory


namespace ArithCoh.Archimedean.AtlasPort

theorem complexScalar_real_det (a : ℂ) :
    (a • (1 : ℂ →L[ℝ] ℂ)).det = Complex.normSq a := by
  have hm : (a • (1 : ℂ →L[ℝ] ℂ)).toLinearMap = Algebra.lmul ℝ ℂ a := by
    ext z
    simp
  change LinearMap.det (a • (1 : ℂ →L[ℝ] ℂ)).toLinearMap = Complex.normSq a
  rw [hm]
  exact Algebra.norm_complex_apply a

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


theorem complexFibreFrameTransition_real_jacobian
    (i j : 𝔛.ι) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    (fderiv ℝ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)) z).det =
      Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) := by
  rw [(complexFibreFrameTransition_hasDerivAt 𝔛 i j hz).complexToReal_fderiv.fderiv]
  exact complexScalar_real_det _

theorem complexFibreFrameTransition_integral_image
    (i j : 𝔛.ι) (s : Set ℂ)
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) (g : ℂ → ℝ) :
    (∫ z in ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)) '' s, g z) =
      ∫ z in s, Complex.normSq (deriv
        ((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z) *
        g (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z) := by
  let T := (complexFibreLineFrameChart 𝔛 i).symm.trans
    (complexFibreLineFrameChart 𝔛 j)
  have hf : ∀ z ∈ s, HasFDerivWithinAt T (deriv T z • (1 : ℂ →L[ℝ] ℂ)) s z :=
    fun z hz => (complexFibreFrameTransition_hasDerivAt 𝔛 i j
      (hsub hz)).complexToReal_fderiv.hasFDerivWithinAt
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hs hf
    (T.injOn.mono hsub) g
  simp only [complexScalar_real_det, abs_of_nonneg (Complex.normSq_nonneg _),
    smul_eq_mul] at h
  exact h

theorem complexFibreFrameTransition_integrable_image_iff
    (i j : 𝔛.ι) (s : Set ℂ)
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) (g : ℂ → ℝ) :
    IntegrableOn g (((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)) '' s) ↔
      IntegrableOn (fun z => Complex.normSq (deriv
        ((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z) *
        g (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z)) s := by
  let T := (complexFibreLineFrameChart 𝔛 i).symm.trans
    (complexFibreLineFrameChart 𝔛 j)
  have hf : ∀ z ∈ s, HasFDerivWithinAt T (deriv T z • (1 : ℂ →L[ℝ] ℂ)) s z :=
    fun z hz => (complexFibreFrameTransition_hasDerivAt 𝔛 i j
      (hsub hz)).complexToReal_fderiv.hasFDerivWithinAt
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hf
    (T.injOn.mono hsub) g
  simp only [complexScalar_real_det, abs_of_nonneg (Complex.normSq_nonneg _),
    smul_eq_mul] at h
  exact h

end ArithCoh.Archimedean.AtlasPort