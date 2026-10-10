module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! The actual real-coordinate mixed Wirtinger derivative. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

def chartHeatRealWirtinger (f : ℂ → ℝ) (x : ℂ) : ℂ :=
  ((fderiv ℝ f x 1 : ℂ) - Complex.I * (fderiv ℝ f x Complex.I : ℂ)) / 2

theorem chartHeatRealWirtinger_fderiv {f : ℂ → ℝ} {x : ℂ}
    (hf : ContDiffAt ℝ 2 f x) (v : ℂ) :
    fderiv ℝ (chartHeatRealWirtinger f) x v =
      ((fderiv ℝ (fderiv ℝ f) x v 1 : ℂ) -
        Complex.I * (fderiv ℝ (fderiv ℝ f) x v Complex.I : ℂ)) / 2 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he (w : ℂ) : HasFDerivAt (fun y => (fderiv ℝ f y w : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ (fderiv ℝ f) x).flip w)) x := by
    convert Complex.ofRealCLM.hasFDerivAt.comp x
      (hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)) using 1 <;> simp
  have hp := ((he 1).sub ((he Complex.I).const_mul Complex.I)).mul_const (2 : ℂ)⁻¹
  have h := congrArg (fun T : ℂ →L[ℝ] ℂ => T v) hp.fderiv
  change fderiv ℝ (fun y =>
    ((fderiv ℝ f y 1 : ℂ) - Complex.I * (fderiv ℝ f y Complex.I : ℂ)) / 2) x v = _
  simpa [div_eq_mul_inv, mul_comm] using h

theorem chartHeatRealWirtinger_dbar_eq_trace {f : ℂ → ℝ} {x : ℂ}
    (hf : ContDiffAt ℝ 2 f x) :
    (fderiv ℝ (chartHeatRealWirtinger f) x 1 +
      Complex.I * fderiv ℝ (chartHeatRealWirtinger f) x Complex.I) / 2 =
      (((fderiv ℝ (fderiv ℝ f) x 1 1 +
        fderiv ℝ (fderiv ℝ f) x Complex.I Complex.I : ℝ) : ℂ) / 4) := by
  rw [chartHeatRealWirtinger_fderiv hf, chartHeatRealWirtinger_fderiv hf]
  have hs := (hf.isSymmSndFDerivAt (by simp)).eq (1 : ℂ) Complex.I
  rw [hs]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

end ArithCoh.Archimedean
