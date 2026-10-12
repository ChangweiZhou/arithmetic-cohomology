module

public import RequestProject.Archimedean.WentworthReverseFayUniformPolydisk
public import Mathlib.Analysis.Complex.LocallyUniformLimit

set_option autoImplicit false

/-!
# W08 Lemma 4.9: holomorphic plumbing-parameter Fay series

The last reverse producer derived normal convergence and joint
continuity of sum_n c_n(t) x^n from a single Cauchy bound.
This file upgrades the conclusion for fixed |x|<R:

  t ↦ sum_n c_n(t) x^n

is HOLOMORPHIC on the plumbing parameter disk, and the parameter
derivative is given by the sum of termwise derivatives there.

The upgrade uses the genuine pinned Mathlib complex Weierstrass
theorems Complex.differentiableOn_tsum_of_summable_norm and
Complex.hasSum_deriv_of_summable_norm instead of assuming the
analyticity of a convergent coefficient series.

A jointly holomorphic Fay family on C² still needs the
geometric/analytic two-variable realization. The uniform Cauchy
bound and coefficient differentiability are the exact source
conditions for this parameter-wise step.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

open Filter

/-- Uniform geometric bound for Fay coefficient terms over the
whole OPEN parameter disk, with one fixed spatial coordinate x. -/
theorem fay_parameter_uniform_majorant
    (c : ℕ → ℂ → ℂ) (M R δ : ℝ)
    (hM : 0 ≤ M) (hR : 0 < R)
    (hCauchy : ∀ (n : ℕ) (t : ℂ),
      t ∈ Metric.ball 0 δ →
      ‖c n t‖ ≤ M * R⁻¹ ^ n)
    (x : ℂ) (hx : ‖x‖ < R) :
    Summable (fun n : ℕ => M * (‖x‖ / R) ^ n) ∧
      ∀ (n : ℕ) (t : ℂ),
        t ∈ Metric.ball 0 δ →
        ‖c n t * x ^ n‖ ≤ M * (‖x‖ / R) ^ n := by
  have hq0 : 0 ≤ ‖x‖ / R :=
    div_nonneg (norm_nonneg x) hR.le
  have hq1 : ‖x‖ / R < 1 :=
    (div_lt_iff₀ hR).mpr (by simpa using hx)
  refine ⟨(summable_geometric_of_lt_one hq0 hq1).mul_left M, ?_⟩
  intro n t ht
  calc
    ‖c n t * x ^ n‖ =
        ‖c n t‖ * ‖x‖ ^ n := by rw [norm_mul, norm_pow]
    _ ≤ (M * R⁻¹ ^ n) * ‖x‖ ^ n :=
      mul_le_mul_of_nonneg_right (hCauchy n t ht)
        (pow_nonneg (norm_nonneg x) n)
    _ = M * (‖x‖ / R) ^ n := by
      rw [div_eq_mul_inv, mul_pow]
      ring

/-- The actual Fay series is parameter-wise holomorphic, not only
jointly continuous. The conclusion is on the ORIGINAL open
plumbing parameter disk, not a formal series object. -/
theorem fay_coefficient_sum_holomorphic_parameter
    (c : ℕ → ℂ → ℂ) (M R δ : ℝ)
    (hM : 0 ≤ M) (hR : 0 < R)
    (hDiff : ∀ n, DifferentiableOn ℂ (c n) (Metric.ball 0 δ))
    (hCauchy : ∀ (n : ℕ) (t : ℂ),
      t ∈ Metric.ball 0 δ →
      ‖c n t‖ ≤ M * R⁻¹ ^ n)
    (x : ℂ) (hx : ‖x‖ < R) :
    DifferentiableOn ℂ
      (fun t : ℂ => fayAnalyticCoefficientSum c (t,x))
      (Metric.ball 0 δ) := by
  obtain ⟨hGeom, hBound⟩ :=
    fay_parameter_uniform_majorant c M R δ hM hR hCauchy x hx
  have hTerm : ∀ n, DifferentiableOn ℂ
      (fun t : ℂ => c n t * x ^ n) (Metric.ball 0 δ) := by
    intro n
    exact (hDiff n).mul_const (x ^ n)
  exact Complex.differentiableOn_tsum_of_summable_norm
    hGeom hTerm Metric.isOpen_ball hBound

/-- Parameter-wise differentiated Fay sum. It is an ACTUAL
convergent series of the derivatives of its holomorphic terms,
not a formally manipulated infinite expression. -/
theorem fay_coefficient_sum_derivative_hasSum
    (c : ℕ → ℂ → ℂ) (M R δ : ℝ)
    (hM : 0 ≤ M) (hR : 0 < R)
    (hDiff : ∀ n, DifferentiableOn ℂ (c n) (Metric.ball 0 δ))
    (hCauchy : ∀ (n : ℕ) (t : ℂ),
      t ∈ Metric.ball 0 δ →
      ‖c n t‖ ≤ M * R⁻¹ ^ n)
    (x : ℂ) (hx : ‖x‖ < R)
    (t : ℂ) (ht : t ∈ Metric.ball 0 δ) :
    HasSum
      (fun n : ℕ => deriv (fun s : ℂ => c n s * x ^ n) t)
      (deriv (fun s : ℂ => fayAnalyticCoefficientSum c (s,x)) t) := by
  obtain ⟨hGeom, hBound⟩ :=
    fay_parameter_uniform_majorant c M R δ hM hR hCauchy x hx
  have hTerm : ∀ n, DifferentiableOn ℂ
      (fun s : ℂ => c n s * x ^ n) (Metric.ball 0 δ) := by
    intro n
    exact (hDiff n).mul_const (x ^ n)
  exact Complex.hasSum_deriv_of_summable_norm
    hGeom hTerm Metric.isOpen_ball hBound ht

end ArithCoh.Archimedean.WentworthReverse
end
