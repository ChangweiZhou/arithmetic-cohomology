module

public import RequestProject.Archimedean.WentworthDecayingFourierTest
public import RequestProject.Archimedean.WentworthHarmonicCollarWronskian
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! Actual signed-frequency exponential transport of the Fourier-tested
Robin remainder -∂t u-|n|u for harmonic periodic collar fields. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle MeasureTheory Set

def decayingModeRobinComponent
    (u : Plane → ℝ) (L : ℂ →L[ℝ] ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  (∫ θ in 0..(2 * Real.pi),
    L (fourier n (θ : Angle)) * (-(frequency n) * u (t, θ))) -
  (∫ θ in 0..(2 * Real.pi),
    L (fourier n (θ : Angle)) * dx u (t, θ))

theorem skewFlux_decayingMode_eq
    (u : Plane → ℝ) (L : ℂ →L[ℝ] ℝ) (n : ℤ) (a t : ℝ) :
    mixedNormalFlux u (decayingModePart L n a) (2 * Real.pi) t -
      mixedNormalFlux (decayingModePart L n a) u (2 * Real.pi) t =
    Real.exp (frequency n * (a - t)) * decayingModeRobinComponent u L n t := by
  change
    (∫ θ in 0..(2 * Real.pi),
      u (t, θ) * dx (decayingModePart L n a) (t, θ)) -
    (∫ θ in 0..(2 * Real.pi),
      decayingModePart L n a (t, θ) * dx u (t, θ)) = _
  have hfirst :
      (fun θ : ℝ => u (t, θ) * dx (decayingModePart L n a) (t, θ)) =
      fun θ : ℝ => Real.exp (frequency n * (a - t)) *
        (L (fourier n (θ : Angle)) * (-(frequency n) * u (t, θ))) := by
    funext θ
    rw [decayingModePart_dx, decayingModePart_value]
    ring
  have hsecond :
      (fun θ : ℝ => decayingModePart L n a (t, θ) * dx u (t, θ)) =
      fun θ : ℝ => Real.exp (frequency n * (a - t)) *
        (L (fourier n (θ : Angle)) * dx u (t, θ)) := by
    funext θ
    rw [decayingModePart_value]
    ring
  rw [hfirst, hsecond, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  unfold decayingModeRobinComponent
  ring

theorem decayingModeRobinComponent_transport
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (a b : ℝ) (hab : a ≤ b)
    (hharm : ∀ p ∈ Icc (a, 0) (b, 2 * Real.pi), laplace u p = 0)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) :
    decayingModeRobinComponent u L n a =
      Real.exp (frequency n * (a - b)) *
        decayingModeRobinComponent u L n b := by
  let v := decayingModePart L n a
  have hv : ContDiff ℝ 2 v := decayingModePart_contDiff L n a
  have hvper : ∀ t, Function.Periodic (fun θ => v (t, θ))
      (2 * Real.pi) := decayingModePart_periodic L n a
  have hvharm : ∀ p ∈ Icc (a, 0) (b, 2 * Real.pi),
      laplace v p = 0 := by
    intro p hp
    exact decayingModePart_laplace L n a p
  have hW := periodic_harmonic_mixedWronskian_const
    u v hu hv (2 * Real.pi) (by positivity) hper hvper
    a b 0 hab (by simpa only [zero_add] using hharm)
    (by simpa only [zero_add] using hvharm)
  change
    mixedNormalFlux u (decayingModePart L n a) (2 * Real.pi) b -
      mixedNormalFlux (decayingModePart L n a) u (2 * Real.pi) b =
    mixedNormalFlux u (decayingModePart L n a) (2 * Real.pi) a -
      mixedNormalFlux (decayingModePart L n a) u (2 * Real.pi) a at hW
  rw [skewFlux_decayingMode_eq u L n a b,
    skewFlux_decayingMode_eq u L n a a] at hW
  simpa only [sub_self, mul_zero, Real.exp_zero, one_mul] using hW.symm

theorem decayingModeRobinComponent_abs_le
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (a b : ℝ) (hab : a ≤ b)
    (hharm : ∀ p ∈ Icc (a, 0) (b, 2 * Real.pi), laplace u p = 0)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) :
    |decayingModeRobinComponent u L n a| ≤
      |decayingModeRobinComponent u L n b| := by
  have ht := decayingModeRobinComponent_transport
    u hu hper a b hab hharm L n
  have he : Real.exp (frequency n * (a - b)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (frequency_nonneg n)
        (sub_nonpos.mpr hab))
  calc
    |decayingModeRobinComponent u L n a| =
        Real.exp (frequency n * (a - b)) *
          |decayingModeRobinComponent u L n b| := by
      rw [ht, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ 1 * |decayingModeRobinComponent u L n b| :=
      mul_le_mul_of_nonneg_right he (abs_nonneg _)
    _ = |decayingModeRobinComponent u L n b| := one_mul _

end ArithCoh.Archimedean.WentworthCollar
end
