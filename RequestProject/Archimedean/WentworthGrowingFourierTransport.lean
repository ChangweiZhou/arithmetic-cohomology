module

public import RequestProject.Archimedean.WentworthGrowingFourierTest
public import RequestProject.Archimedean.WentworthDecayingFourierTransport
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# The second, independent harmonic Wronskian and growing Fourier transport

The prior decaying test transported the ORIGINAL normal-minus-|D|
Robin remainder. This complementary GROWING signed-frequency test
transports normal-plus-|D|. Together the two transports determine
both original boundary values and normals from the values on two
separated circles, permitting the two-circle Robin estimate without
an assumed outer normal bound.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle MeasureTheory Set

/-- Original signed-frequency value coefficient before 1/(2π) Haar scaling. -/
def harmonicModeValueComponent
    (u : Plane → ℝ) (L : ℂ →L[ℝ] ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  ∫ θ : ℝ in 0..(2 * Real.pi), L (fourier n (θ : Angle)) * u (t, θ)

/-- Complementary real Fourier Robin test: -∂t u + |n| u. -/
def growingModeRobinComponent
    (u : Plane → ℝ) (L : ℂ →L[ℝ] ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  (∫ θ : ℝ in 0..(2 * Real.pi),
    L (fourier n (θ : Angle)) * (frequency n * u (t, θ))) -
  (∫ θ : ℝ in 0..(2 * Real.pi),
    L (fourier n (θ : Angle)) * dx u (t, θ))

/-- Genuine skew-flux pairing with the ACTUAL growing harmonic test. -/
theorem skewFlux_growingMode_eq
    (u : Plane → ℝ) (L : ℂ →L[ℝ] ℝ) (n : ℤ) (a t : ℝ) :
    mixedNormalFlux u (growingModePart L n a) (2 * Real.pi) t -
      mixedNormalFlux (growingModePart L n a) u (2 * Real.pi) t =
    Real.exp (frequency n * (t - a)) * growingModeRobinComponent u L n t := by
  change
    (∫ θ : ℝ in 0..(2 * Real.pi),
      u (t, θ) * dx (growingModePart L n a) (t, θ)) -
    (∫ θ : ℝ in 0..(2 * Real.pi),
      growingModePart L n a (t, θ) * dx u (t, θ)) = _
  have hfirst :
      (fun θ : ℝ => u (t, θ) * dx (growingModePart L n a) (t, θ)) =
      fun θ : ℝ => Real.exp (frequency n * (t - a)) *
        (L (fourier n (θ : Angle)) * (frequency n * u (t, θ))) := by
    funext θ
    rw [growingModePart_dx, growingModePart_value]
    ring
  have hsecond :
      (fun θ : ℝ => growingModePart L n a (t, θ) * dx u (t, θ)) =
      fun θ : ℝ => Real.exp (frequency n * (t - a)) *
        (L (fourier n (θ : Angle)) * dx u (t, θ)) := by
    funext θ
    rw [growingModePart_value]
    ring
  rw [hfirst, hsecond, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  unfold growingModeRobinComponent
  ring

/-- Exact positive-mode counterpart of the decaying Wronskian:
GROWING Fourier Robin data at a equal their exponentially weighted
values at b; NO geometric extension or uniform bound is postulated. -/
theorem growingModeRobinComponent_transport
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ : ℝ => u (t, θ)) (2 * Real.pi))
    (a b : ℝ) (hab : a ≤ b)
    (hharm : ∀ p ∈ Icc (a, 0) (b, 2 * Real.pi), laplace u p = 0)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) :
    growingModeRobinComponent u L n a =
      Real.exp (frequency n * (b - a)) * growingModeRobinComponent u L n b := by
  let v := growingModePart L n a
  have hv : ContDiff ℝ 2 v := growingModePart_contDiff L n a
  have hvper : ∀ t, Function.Periodic (fun θ : ℝ => v (t, θ))
      (2 * Real.pi) := growingModePart_periodic L n a
  have hvharm : ∀ p ∈ Icc (a, 0) (b, 2 * Real.pi),
      laplace v p = 0 := by
    intro p hp
    exact growingModePart_laplace L n a p
  have hW := periodic_harmonic_mixedWronskian_const
    u v hu hv (2 * Real.pi) (by positivity) hper hvper
    a b 0 hab (by simpa only [zero_add] using hharm)
    (by simpa only [zero_add] using hvharm)
  change
    mixedNormalFlux u (growingModePart L n a) (2 * Real.pi) b -
      mixedNormalFlux (growingModePart L n a) u (2 * Real.pi) b =
    mixedNormalFlux u (growingModePart L n a) (2 * Real.pi) a -
      mixedNormalFlux (growingModePart L n a) u (2 * Real.pi) a at hW
  rw [skewFlux_growingMode_eq u L n a b,
    skewFlux_growingMode_eq u L n a a] at hW
  simpa only [sub_self, mul_zero, Real.exp_zero, one_mul] using hW.symm

/-- The two independently transported REAL Robin components recover
2|n| times the LITERAL Fourier-tested original circle value. -/
theorem growing_sub_decaying_eq_twice_frequency_value
    (u : Plane → ℝ) (L : ℂ →L[ℝ] ℝ) (n : ℤ) (t : ℝ) :
    growingModeRobinComponent u L n t -
      decayingModeRobinComponent u L n t =
    2 * frequency n * harmonicModeValueComponent u L n t := by
  have hPos :
      (∫ θ : ℝ in 0..(2 * Real.pi),
        L (fourier n (θ : Angle)) * (frequency n * u (t, θ))) =
      frequency n * harmonicModeValueComponent u L n t := by
    have h :
        (fun θ : ℝ => L (fourier n (θ : Angle)) * (frequency n * u (t, θ))) =
        fun θ : ℝ => frequency n * (L (fourier n (θ : Angle)) * u (t, θ)) := by
      funext θ
      ring
    rw [h, intervalIntegral.integral_const_mul]
    rfl
  have hNeg :
      (∫ θ : ℝ in 0..(2 * Real.pi),
        L (fourier n (θ : Angle)) * (-(frequency n) * u (t, θ))) =
      -(frequency n) * harmonicModeValueComponent u L n t := by
    have h :
        (fun θ : ℝ => L (fourier n (θ : Angle)) * (-(frequency n) * u (t, θ))) =
        fun θ : ℝ => -(frequency n) * (L (fourier n (θ : Angle)) * u (t, θ)) := by
      funext θ
      ring
    rw [h, intervalIntegral.integral_const_mul]
    rfl
  unfold growingModeRobinComponent decayingModeRobinComponent
  rw [hPos, hNeg]
  ring

end ArithCoh.Archimedean.WentworthCollar
end
