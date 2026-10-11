module

public import RequestProject.Archimedean.WentworthRealFourierHaarTests
public import RequestProject.Archimedean.WentworthCollarSmoothDomain

set_option autoImplicit false

/-!
# The genuine harmonic collar Robin remainder contracts in circle Haar L²

The normal-minus-|D| remainder is defined as an ACTUAL vector in the
two-sided complex Haar L² circle Hilbert space. The pre-existing Wronskian
and decaying real-mode test give its precise Fourier coefficient transport.
The L² contraction follows from the true Hilbert-basis Fourier isometry
and Mathlib's lp² finite-sum norm comparison, not a supplied Q bound.

This is a transfer between two physical circles for ONE smooth harmonic
collar field. It is NOT boundedness of the exterior DtN correction
as an operator on arbitrary input boundary values.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle MeasureTheory Set
open scoped ENNReal

/-- Actual real smooth harmonic collar Robin remainder, in the GENUINE
two-sided complex Haar L² boundary Hilbert space. It is the negative
outward logarithmic normal minus the full |n| Fourier multiplier. -/
def collarRobinRemainder
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (t : ℝ) : H :=
  -(longitudinalTrace u hu hper t) -
    absD ⟨boundaryTrace u hu hper t,
      boundaryTrace_mem_absDDomain u hu hper t⟩

/-- The coefficient of the TRUE Haar L² Robin remainder is exactly
its real cosine and sine integrals with the original 1/(2π) factor,
including negative as well as positive Fourier modes. -/
theorem collarRobinRemainder_coeff_realTests
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (t : ℝ) (n : ℤ) :
    coeff (collarRobinRemainder u hu hper t) n =
      (((2 * Real.pi)⁻¹ *
        decayingModeRobinComponent u Complex.reCLM n t : ℝ) : ℂ) -
      Complex.I * (((2 * Real.pi)⁻¹ *
        decayingModeRobinComponent u Complex.imCLM n t : ℝ) : ℂ) := by
  calc
    coeff (collarRobinRemainder u hu hper t) n =
        coeff (-(longitudinalTrace u hu hper t) -
          (frequency n : ℂ) • boundaryTrace u hu hper t) n := by
        simp only [collarRobinRemainder, coeff_sub_genuine, coeff_absD,
          coeff_neg_genuine, coeff_smul]
    _ = _ := coeff_radialRobinTrace_eq_realTests u hu hper t n

/-- This is the actual frequency-by-frequency exponential damping on a
harmonic collar for the FULL complex two-sided Haar Fourier remainder. -/
theorem collarRobinRemainder_coeff_transport
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (a b : ℝ) (hab : a ≤ b)
    (hharm : ∀ p ∈ Icc (a, 0) (b, 2 * Real.pi), laplace u p = 0)
    (n : ℤ) :
    coeff (collarRobinRemainder u hu hper a) n =
      ((Real.exp (frequency n * (a - b)) : ℝ) : ℂ) *
        coeff (collarRobinRemainder u hu hper b) n := by
  have hRe := decayingModeRobinComponent_transport
    u hu hper a b hab hharm Complex.reCLM n
  have hIm := decayingModeRobinComponent_transport
    u hu hper a b hab hharm Complex.imCLM n
  calc
    coeff (collarRobinRemainder u hu hper a) n =
        (((2 * Real.pi)⁻¹ *
          decayingModeRobinComponent u Complex.reCLM n a : ℝ) : ℂ) -
        Complex.I * (((2 * Real.pi)⁻¹ *
          decayingModeRobinComponent u Complex.imCLM n a : ℝ) : ℂ) :=
      collarRobinRemainder_coeff_realTests u hu hper a n
    _ = (Real.exp (frequency n * (a - b)) : ℂ) *
        ((((2 * Real.pi)⁻¹ *
          decayingModeRobinComponent u Complex.reCLM n b : ℝ) : ℂ) -
        Complex.I * (((2 * Real.pi)⁻¹ *
          decayingModeRobinComponent u Complex.imCLM n b : ℝ) : ℂ)) := by
      rw [hRe, hIm]
      push_cast
      ring
    _ = _ := by
      rw [collarRobinRemainder_coeff_realTests u hu hper b n]

/-- Sharp pointwise L² Fourier comparison between two physical
circles, from true harmonic Wronskian transport. -/
theorem collarRobinRemainder_coeff_norm_le
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (a b : ℝ) (hab : a ≤ b)
    (hharm : ∀ p ∈ Icc (a, 0) (b, 2 * Real.pi), laplace u p = 0)
    (n : ℤ) :
    ‖coeff (collarRobinRemainder u hu hper a) n‖ ≤
      ‖coeff (collarRobinRemainder u hu hper b) n‖ := by
  rw [collarRobinRemainder_coeff_transport u hu hper a b hab hharm n,
    norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hFactor : Real.exp (frequency n * (a - b)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (frequency_nonneg n)
        (sub_nonpos.mpr hab))
  calc
    Real.exp (frequency n * (a - b)) *
      ‖coeff (collarRobinRemainder u hu hper b) n‖ ≤
      1 * ‖coeff (collarRobinRemainder u hu hper b) n‖ :=
        mul_le_mul_of_nonneg_right hFactor (norm_nonneg _)
    _ = _ := one_mul _

/-- The ACTUAL smooth collar operator-valued remainder obeys
an unconditional L² contraction between two physical circles.
This quantitative result combines the signed Fourier transport
with the FULL two-sided lp² norm, not the one-sided Hilbert model. -/
theorem collarRobinRemainder_norm_le_outer
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (a b : ℝ) (hab : a ≤ b)
    (hharm : ∀ p ∈ Icc (a, 0) (b, 2 * Real.pi), laplace u p = 0) :
    ‖collarRobinRemainder u hu hper a‖ ≤
      ‖collarRobinRemainder u hu hper b‖ := by
  let qA := collarRobinRemainder u hu hper a
  let qB := collarRobinRemainder u hu hper b
  have hPointwise (n : ℤ) :
      ‖(transform qA) n‖ ≤ ‖(transform qB) n‖ := by
    change ‖coeff qA n‖ ≤ ‖coeff qB n‖
    exact collarRobinRemainder_coeff_norm_le u hu hper a b hab hharm n
  have hLp : ‖transform qA‖ ≤ ‖transform qB‖ := by
    apply lp.norm_le_of_forall_sum_le
      (by norm_num : 0 < (2 : ENNReal).toReal) (norm_nonneg _)
    intro s
    calc
      ∑ n ∈ s, ‖(transform qA) n‖ ^ (2 : ENNReal).toReal ≤
          ∑ n ∈ s, ‖(transform qB) n‖ ^ (2 : ENNReal).toReal := by
        apply Finset.sum_le_sum
        intro n hn
        exact Real.rpow_le_rpow (norm_nonneg _) (hPointwise n) (by norm_num)
      _ ≤ ‖transform qB‖ ^ (2 : ENNReal).toReal :=
        lp.sum_rpow_le_norm_rpow (by norm_num) (transform qB) s
  calc
    ‖qA‖ = ‖transform qA‖ := (transform.norm_map qA).symm
    _ ≤ ‖transform qB‖ := hLp
    _ = ‖qB‖ := transform.norm_map qB


/-- Exact outer-data control by the ORIGINAL normal and first
angular derivative. The norm of the full |D| boundary value is
the real weak H¹ seminorm; there is NO unproved estimate here
bounding these outer quantities by the INNER input trace. -/
theorem collarRobinRemainder_norm_le_normal_and_H1
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (t : ℝ) :
    ‖collarRobinRemainder u hu hper t‖ ≤
      ‖longitudinalTrace u hu hper t‖ +
      ‖absD ⟨boundaryTrace u hu hper t,
        boundaryTrace_mem_absDDomain u hu hper t⟩‖ := by
  unfold collarRobinRemainder
  simpa only [norm_neg] using
    norm_sub_le (-(longitudinalTrace u hu hper t))
      (absD ⟨boundaryTrace u hu hper t,
        boundaryTrace_mem_absDDomain u hu hper t⟩)

/-- Combining the harmonic Fourier contraction and the literal
outer normal/H¹ trace triangle inequality gives one geometry-independent
constant on the full original smooth harmonic collar. -/
theorem collarRobinRemainder_norm_le_outer_normal_and_H1
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (a b : ℝ) (hab : a ≤ b)
    (hharm : ∀ p ∈ Icc (a, 0) (b, 2 * Real.pi), laplace u p = 0) :
    ‖collarRobinRemainder u hu hper a‖ ≤
      ‖longitudinalTrace u hu hper b‖ +
      ‖absD ⟨boundaryTrace u hu hper b,
        boundaryTrace_mem_absDDomain u hu hper b⟩‖ :=
  (collarRobinRemainder_norm_le_outer u hu hper a b hab hharm).trans
    (collarRobinRemainder_norm_le_normal_and_H1 u hu hper b)

end ArithCoh.Archimedean.WentworthCollar
end
