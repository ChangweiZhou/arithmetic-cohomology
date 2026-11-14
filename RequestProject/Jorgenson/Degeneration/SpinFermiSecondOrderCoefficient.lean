module
public import RequestProject.Jorgenson.Degeneration.SpinFermiSecondDerivative
public import RequestProject.Jorgenson.Degeneration.SpinRadialOperator
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem oriented_cosine {a : ℝ} (ha : a ≠ 0) (r : ℝ) :
    Real.cos (-a * orientedCoordinate a r) = Real.sinh r / Real.cosh r := by
  have hc := (logFrameMetric_deriv ha (orientedCoordinate a r)).comp r
    (orientedCoordinate_deriv ha r)
  have hd : HasDerivAt (fun t => logFrameMetric a (orientedCoordinate a t))
      (-(a * Real.sinh r) / (a * Real.cosh r)^2) r := by
    convert (((Real.hasDerivAt_cosh r).const_mul a).inv
      (mul_ne_zero ha (Real.cosh_pos r).ne')) using 1
    funext t
    simpa only [Pi.inv_apply, one_div] using oriented_frameMetric ha t
  have he := hc.unique hd
  field_simp [ha, (Real.cosh_pos r).ne'] at he ⊢
  nlinarith

theorem fermiSecondOrder_coefficient {a : ℝ} (ha : a ≠ 0)
    (n : ℤ) (r : ℝ) (v v₁ v₂ : ℂ) :
    -(((Collar.lam a (orientedCoordinate a r))^2 : ℝ) *
        logFrameMetric a (orientedCoordinate a r) : ℂ)⁻¹ *
      ((logFrameMetric a (orientedCoordinate a r) : ℂ) *
        (v₂ - (((n : ℝ)+1/2 : ℂ))^2*v) -
      (Real.cos (-a*orientedCoordinate a r) : ℂ) *
        (v₁ - (((n : ℝ)+1/2 : ℂ))*v)) =
      -((1/(a*Real.cosh r) : ℂ)^2*v₂ -
        (Real.sinh r/(a*Real.cosh r^2) : ℝ)*v₁) +
      (radialPotential (2*Real.pi*a) (frequency n (1/2)) r : ℂ)*v := by
  rw [oriented_lam ha, oriented_frameMetric ha, oriented_cosine ha]
  unfold radialPotential frequency warp
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ha,
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos r).ne', Real.pi_ne_zero]
  <;> ring
end ArithCoh.Jorgenson.Degeneration.Spin
