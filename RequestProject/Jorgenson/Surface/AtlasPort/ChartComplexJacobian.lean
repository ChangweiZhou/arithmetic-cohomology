module

public import RequestProject.Jorgenson.Surface.AtlasPort.ChartJacobian

/-! New complex-valued integration for the original curve transitions.
The actual derivative/Jacobian proves both Bochner change of variables and
integrability equivalence on every measurable overlap subset. This narrow
producer needs no partition, metric, or supplied integral identity.
Fresh Lean validation required, 2026-10-10. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory


namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


/-- The same actual real Jacobian acts on complex-valued integrands. -/
theorem complexFibreFrameTransition_complex_integral_image
    (i j : 𝔛.ι) (s : Set ℂ)
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) (g : ℂ → ℂ) :
    (∫ z in ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)) '' s, g z) =
      ∫ z in s, (Complex.normSq (deriv
        ((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z) : ℂ) *
        g (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z) := by
  let T := (complexFibreLineFrameChart 𝔛 i).symm.trans
    (complexFibreLineFrameChart 𝔛 j)
  have hf : ∀ z ∈ s, HasFDerivWithinAt T (deriv T z • (1 : ℂ →L[ℝ] ℂ)) s z :=
    fun z hz => (complexFibreFrameTransition_hasDerivAt 𝔛 i j
      (hsub hz)).complexToReal_fderiv.hasFDerivWithinAt
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hs hf
    (T.injOn.mono hsub) g
  simpa only [complexScalar_real_det, abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.real_smul] using h

theorem complexFibreFrameTransition_complex_integrable_image_iff
    (i j : 𝔛.ι) (s : Set ℂ)
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) (g : ℂ → ℂ) :
    IntegrableOn g (((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)) '' s) ↔
      IntegrableOn (fun z => (Complex.normSq (deriv
        ((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z) : ℂ) *
        g (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z)) s := by
  let T := (complexFibreLineFrameChart 𝔛 i).symm.trans
    (complexFibreLineFrameChart 𝔛 j)
  have hf : ∀ z ∈ s, HasFDerivWithinAt T (deriv T z • (1 : ℂ →L[ℝ] ℂ)) s z :=
    fun z hz => (complexFibreFrameTransition_hasDerivAt 𝔛 i j
      (hsub hz)).complexToReal_fderiv.hasFDerivWithinAt
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hf
    (T.injOn.mono hsub) g
  simpa only [complexScalar_real_det, abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.real_smul] using h

end ArithCoh.Archimedean.AtlasPort