module

public import RequestProject.Archimedean.WentworthHarmonicRadialReflection
public import RequestProject.Archimedean.WentworthDiskModePartPolar

set_option autoImplicit false

/-! Genuine harmonic decaying test for every signed Fourier frequency,
including both real components and the zero mode. Constructed by
reflecting the existing genuine harmonic disk polynomial in log radius. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle

def decayingModePart (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b : ℝ) :
    Plane → ℝ :=
  radialReflectField b (logPullback (diskModePart L n (Real.exp b)))

theorem decayingModePart_value
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b t θ : ℝ) :
    decayingModePart L n b (t, θ) =
      Real.exp (frequency n * (b - t)) * L (fourier n (θ : Angle)) := by
  change L (diskMode n (Real.exp b)
      (complexCoordinate (logPolar (2 * b - t, θ)))) = _
  rw [complexCoordinate_logPolar,
    diskMode_polar n (Real.exp b) (Real.exp (2 * b - t)) (θ : Angle),
    map_smul]
  change (Real.exp (2 * b - t) / Real.exp b) ^ n.natAbs *
      L (fourier n (θ : Angle)) = _
  have hratio : Real.exp (2 * b - t) / Real.exp b = Real.exp (b - t) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hratio, ← Real.exp_nat_mul]
  rfl

theorem decayingModePart_contDiff
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b : ℝ) :
    ContDiff ℝ 2 (decayingModePart L n b) :=
  radialReflectField_contDiff b
    (contDiff_logPullback (diskModePart_contDiff L n (Real.exp b)))

theorem decayingModePart_laplace
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b : ℝ) (p : Plane) :
    laplace (decayingModePart L n b) p = 0 := by
  change laplace (radialReflectField b
      (logPullback (diskModePart L n (Real.exp b)))) p = 0
  rw [laplace_radialReflectField b
    (contDiff_logPullback (diskModePart_contDiff L n (Real.exp b))),
    laplace_logPullback (diskModePart_contDiff L n (Real.exp b)),
    diskModePart_laplace, mul_zero]

theorem decayingModePart_periodic
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b t : ℝ) :
    Function.Periodic (fun θ => decayingModePart L n b (t, θ))
      (2 * Real.pi) := by
  exact logPullback_periodic (diskModePart L n (Real.exp b)) (2 * b - t)

theorem decayingModePart_boundary
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b θ : ℝ) :
    decayingModePart L n b (b, θ) = L (fourier n (θ : Angle)) := by
  rw [decayingModePart_value]
  simp

theorem decayingModePart_dx
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b t θ : ℝ) :
    dx (decayingModePart L n b) (t, θ) =
      -(frequency n) * decayingModePart L n b (t, θ) := by
  have hd : Differentiable ℝ (decayingModePart L n b) :=
    (decayingModePart_contDiff L n b).differentiable (by norm_num)
  rw [dx_eq_deriv_slice hd]
  have hfun :
      (fun s : ℝ => decayingModePart L n b (s, θ)) =
      fun s => Real.exp (frequency n * (b - s)) *
        L (fourier n (θ : Angle)) := by
    funext s
    exact decayingModePart_value L n b s θ
  rw [hfun]
  have hlinear : HasDerivAt (fun s : ℝ => frequency n * (b - s))
      (-frequency n) t := by
    simpa only [zero_sub, smul_eq_mul, mul_neg, mul_one] using
      ((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul (frequency n)
  have hexp := (Real.hasDerivAt_exp (frequency n * (b - t))).comp t hlinear
  have hproduct := hexp.mul_const (L (fourier n (θ : Angle)))
  rw [show (fun s : ℝ => Real.exp (frequency n * (b - s)) *
      L (fourier n (θ : Angle))) =
      (fun y => (Real.exp ∘ fun s => frequency n * (b - s)) y *
        L (fourier n (θ : Angle))) from rfl,
    hproduct.deriv, decayingModePart_value]
  ring

theorem decayingModePart_exterior_normal
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b t θ : ℝ) :
    -(dx (decayingModePart L n b) (t, θ)) =
      frequency n * decayingModePart L n b (t, θ) := by
  rw [decayingModePart_dx]
  ring

end ArithCoh.Archimedean.WentworthCollar
end
