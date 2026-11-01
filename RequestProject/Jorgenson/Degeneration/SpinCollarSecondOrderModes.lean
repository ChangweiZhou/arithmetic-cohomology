module
public import RequestProject.Jorgenson.Degeneration.SpinSecondOrderModes
public import RequestProject.Jorgenson.Degeneration.SpinChernConnection
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem collarSecondOrder_mode (τ : Plumbing.Parameter) (n : ℤ) (v : ℝ → ℂ) (w : ℂ)
    (hv : ∀ s, DifferentiableAt ℝ v s) (v'' : ℂ)
    (hv2 : HasDerivAt (deriv v) v'' w.re) :
    weightedSecondOrderCoefficient
      (fun z => (Plumbing.modelDensity τ z.re : ℂ))
      (fun z => (logFrameMetric (Real.pi / τ.logLength) z.re : ℂ))
      (complexModeCoefficient n v) w =
      -((Plumbing.modelDensity τ w.re : ℂ) *
          (logFrameMetric (Real.pi / τ.logLength) w.re : ℂ))⁻¹ *
        ((logFrameMetric (Real.pi / τ.logLength) w.re : ℂ) *
          (v'' - (((n : ℝ)+1/2 : ℂ))^2 * v w.re) -
        (Real.cos (-(Real.pi / τ.logLength) * w.re) : ℂ) *
          (deriv v w.re - (((n : ℝ)+1/2 : ℂ)) * v w.re)) *
        angularMode n (1/2) (w.im/(2*Real.pi)) := by
  have ha : Real.pi / τ.logLength ≠ 0 := div_ne_zero Real.pi_ne_zero τ.logLength_pos.ne'
  have hH := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt w.re
    (logFrameMetric_deriv ha w.re)
  convert weightedSecondOrder_mode n
    (fun s => (Plumbing.modelDensity τ s : ℂ))
    (fun s => (logFrameMetric (Real.pi / τ.logLength) s : ℂ)) v w hv
    _ v'' hH hv2 using 1 <;> simp [sub_eq_add_neg]
end ArithCoh.Jorgenson.Degeneration.Spin
