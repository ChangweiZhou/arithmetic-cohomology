module

public import RequestProject.Archimedean.WentworthDecayingFourierTransport
public import RequestProject.Archimedean.WentworthDiskModePartTrace
public import RequestProject.Archimedean.WentworthCollarSmoothDomain
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Signed real Fourier tests are genuine probability-Haar L² pairings

The original real cosine/sine interval tests are identified exactly
with complex inner products in the genuine circle Haar L² space,
including the 1/(2π) factor and the sign of the sine coefficient.
No one-sided Fourier model or bounded perturbation is supplied.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

/-- Coefficients of differences follow from the genuine two-sided
complex Hilbert-basis Fourier transform. -/
theorem coeff_sub_genuine (f g : H) (n : ℤ) :
    coeff (f - g) n = coeff f n - coeff g n := by
  simp only [coeff, map_sub, lp.coeFn_sub, Pi.sub_apply]

theorem coeff_neg_genuine (f : H) (n : ℤ) :
    coeff (-f) n = -coeff f n := by
  simp only [coeff, map_neg, lp.coeFn_neg, Pi.neg_apply]

end ArithCoh.Archimedean.WentworthCircle

namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle MeasureTheory

/-- The actual periodic real function tested against either real
component of the signed Fourier basis equals the exact Haar inner
product. The theorem fixes the original circumference factor. -/
theorem inner_modePartH_periodicTrace
    (L : ℂ →L[ℝ] ℝ) (n : ℤ)
    (f : ℝ → ℝ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    inner ℂ (modePartH L n) (periodicTrace f hf hp) =
      (((2 * Real.pi)⁻¹ *
        ∫ θ : ℝ in 0..(2 * Real.pi), L (fourier n (θ : Angle)) * f θ : ℝ) : ℂ) := by
  rw [← roundDiskTrace_diskModePart L n 0]
  unfold roundDiskTrace boundaryTrace
  rw [periodicTrace_inner]
  simp only [diskModePart_boundary]

/-- The cosine/sine Haar pairing with the genuine longitudinal
derivative, with no supplied normal functional. -/
theorem inner_modePartH_longitudinalTrace
    (L : ℂ →L[ℝ] ℝ) (n : ℤ)
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ : ℝ => u (t, θ))
      (2 * Real.pi))
    (t : ℝ) :
    inner ℂ (modePartH L n) (longitudinalTrace u hu hper t) =
      (((2 * Real.pi)⁻¹ *
        ∫ θ : ℝ in 0..(2 * Real.pi),
          L (fourier n (θ : Angle)) * dx u (t, θ) : ℝ) : ℂ) :=
  inner_modePartH_periodicTrace L n
    (fun θ : ℝ => dx u (t, θ))
    ((contDiff_dx hu).continuous.comp
      (continuous_const.prodMk continuous_id))
    (dx_periodic (hu.differentiable (by norm_num))
      (2 * Real.pi) hper t)

/-- The cosine/sine Haar pairing with the original circle value. -/
theorem inner_modePartH_boundaryTrace
    (L : ℂ →L[ℝ] ℝ) (n : ℤ)
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ : ℝ => u (t, θ))
      (2 * Real.pi))
    (t : ℝ) :
    inner ℂ (modePartH L n) (boundaryTrace u hu hper t) =
      (((2 * Real.pi)⁻¹ *
        ∫ θ : ℝ in 0..(2 * Real.pi),
          L (fourier n (θ : Angle)) * u (t, θ) : ℝ) : ℂ) :=
  inner_modePartH_periodicTrace L n
    (fun θ : ℝ => u (t, θ))
    (hu.continuous.comp (continuous_const.prodMk continuous_id))
    (hper t)

/-- Exact Haar realization of the ORIGINAL real Robin test
against the genuine cosine or sine component. This remains an
equality on smooth data and makes no unproved L² boundedness
claim about the full exterior operator. -/
theorem inner_modePartH_radialRobinTrace
    (L : ℂ →L[ℝ] ℝ) (n : ℤ)
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ : ℝ => u (t, θ))
      (2 * Real.pi))
    (t : ℝ) :
    inner ℂ (modePartH L n)
        (-(longitudinalTrace u hu hper t) -
          (frequency n : ℂ) • boundaryTrace u hu hper t) =
      (((2 * Real.pi)⁻¹ *
        decayingModeRobinComponent u L n t : ℝ) : ℂ) := by
  have hInt :
      (∫ θ : ℝ in 0..(2 * Real.pi),
        L (fourier n (θ : Angle)) *
          (-(frequency n) * u (t, θ))) =
      -(frequency n) *
        (∫ θ : ℝ in 0..(2 * Real.pi),
          L (fourier n (θ : Angle)) * u (t, θ)) := by
    have heq :
        (fun θ : ℝ => L (fourier n (θ : Angle)) *
          (-(frequency n) * u (t, θ))) =
        fun θ : ℝ => -(frequency n) *
          (L (fourier n (θ : Angle)) * u (t, θ)) := by
      funext θ
      ring
    rw [heq, intervalIntegral.integral_const_mul]
  calc
    _ = -(inner ℂ (modePartH L n) (longitudinalTrace u hu hper t)) -
          (frequency n : ℂ) *
            inner ℂ (modePartH L n) (boundaryTrace u hu hper t) := by
      rw [inner_sub_right, inner_neg_right, inner_smul_right]
    _ = (((2 * Real.pi)⁻¹ *
          decayingModeRobinComponent u L n t : ℝ) : ℂ) := by
      rw [inner_modePartH_longitudinalTrace L n u hu hper t,
        inner_modePartH_boundaryTrace L n u hu hper t]
      unfold decayingModeRobinComponent
      rw [hInt]
      push_cast
      ring

/-- Combine genuine cosine/sine Haar tests into the exact SIGNED
complex Fourier coefficient. The minus-I sign is essential:
the Hilbert inner product is conjugate linear in its first slot. -/
theorem coeff_radialRobinTrace_eq_realTests
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ : ℝ => u (t, θ))
      (2 * Real.pi))
    (t : ℝ) (n : ℤ) :
    coeff
        (-(longitudinalTrace u hu hper t) -
          (frequency n : ℂ) • boundaryTrace u hu hper t) n =
      (((2 * Real.pi)⁻¹ *
        decayingModeRobinComponent u Complex.reCLM n t : ℝ) : ℂ) -
      Complex.I * (((2 * Real.pi)⁻¹ *
        decayingModeRobinComponent u Complex.imCLM n t : ℝ) : ℂ) := by
  let q : H := -(longitudinalTrace u hu hper t) -
    (frequency n : ℂ) • boundaryTrace u hu hper t
  have hc : coeff q n = inner ℂ (mode n) q := by
    simp only [coeff, transform, mode, HilbertBasis.repr_apply_apply]
  change coeff q n = _
  rw [hc, ← modePartH_re_add_im n, inner_add_left, inner_smul_left]
  dsimp only [q]
  rw [inner_modePartH_radialRobinTrace Complex.reCLM n u hu hper t,
      inner_modePartH_radialRobinTrace Complex.imCLM n u hu hper t]
  simp only [Complex.conj_I]
  ring

end ArithCoh.Archimedean.WentworthCollar
end
