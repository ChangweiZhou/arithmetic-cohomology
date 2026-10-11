module

public import RequestProject.Archimedean.ChartWirtingerLaplacian

/-!
# Real-linear postcomposition of the actual Hessian trace

This is a differential calculation with the existing `localEuclideanLaplacian`.
The neighbourhood equality of first derivatives is proved before taking their
second derivatives. In particular, no operator-level reality premise is used.
-/

@[expose] public noncomputable section

open Filter
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

/-- Real-linear postcomposition commutes with each actual second directional
derivative. The equality of first derivatives holds on a neighbourhood. -/
theorem fderiv_realDirectionalDerivative_comp_clm
    (L : ℂ →L[ℝ] ℂ) {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (v w : ℂ) :
    fderiv ℝ (fun u => fderiv ℝ (L ∘ f) u v) z w =
      L (fderiv ℝ (fderiv ℝ f) z w v) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heq : (fun u => fderiv ℝ (L ∘ f) u v) =ᶠ[𝓝 z]
      L ∘ (fun u => fderiv ℝ f u v) := by
    filter_upwards [hf.eventually (by norm_num)] with u hu
    rw [fderiv_comp u L.differentiableAt (hu.differentiableAt (by norm_num)),
      ContinuousLinearMap.fderiv]
    rfl
  have hev : DifferentiableAt ℝ (fun u => fderiv ℝ f u v) z :=
    ((realDerivativeEval v).restrictScalars ℝ).differentiableAt.comp z hd
  rw [heq.fderiv_eq, fderiv_comp z L.differentiableAt hev,
    ContinuousLinearMap.fderiv]
  change L (fderiv ℝ (fun u => fderiv ℝ f u v) z w) = _
  rw [fderiv_realDirectionalDerivative_apply hd v w]

/-- Every continuous real-linear scalar map commutes with the literal
Euclidean Hessian trace on a real C² function. -/
theorem localEuclideanLaplacian_comp_clm
    (L : ℂ →L[ℝ] ℂ) {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    localEuclideanLaplacian (L ∘ f) z = L (localEuclideanLaplacian f z) := by
  rw [localEuclideanLaplacian_eq_directional (L.contDiff.contDiffAt.comp z hf),
    fderiv_realDirectionalDerivative_comp_clm L hf 1 1,
    fderiv_realDirectionalDerivative_comp_clm L hf Complex.I Complex.I]
  exact (map_add L _ _).symm

/-- The actual real-part projection, with values still in the original
complex scalar carrier. -/
def scalarRealProjection : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp Complex.reCLM

@[simp] theorem scalarRealProjection_apply (z : ℂ) :
    scalarRealProjection z = (z.re : ℂ) := rfl

/-- The Hessian-trace Laplacian commutes with taking the real part. -/
theorem localEuclideanLaplacian_realPart {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    localEuclideanLaplacian (fun w => (f w).re) z =
      ((localEuclideanLaplacian f z).re : ℂ) :=
  localEuclideanLaplacian_comp_clm scalarRealProjection hf

/-- Real multiplication commutes with the actual projection. -/
theorem scalarRealProjection_ofReal_mul (r : ℝ) (z : ℂ) :
    scalarRealProjection ((r : ℂ) * z) = (r : ℂ) * scalarRealProjection z := by
  simpa only [Complex.real_smul] using (map_smul scalarRealProjection r z)

end ArithCoh.Archimedean
