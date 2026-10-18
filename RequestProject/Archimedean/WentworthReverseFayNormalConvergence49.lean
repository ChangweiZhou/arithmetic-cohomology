module

public import RequestProject.Archimedean.WentworthReverseLaurentConvergence49
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false

/-!
# W08 Lemma 4.9: constructive Laurent normal convergence from Cauchy bounds

This reverse producer no longer takes local summability of the
opposite-component Fay Laurent series as a separate input.

Assume the precise type of coefficient estimate supplied by
Cauchy estimates on a fixed complex disk:

    ‖c_n‖ <= M R^(-n),   M >= 0, R > 0.

For every |z|<R, the actual Laurent specialization multiplied
by z has an absolutely convergent series, dominated by
M (|z|/R)^n. We construct its sum and prove the local HasSum
fact used in analytic germ uniqueness.

This is genuine normal-convergence mathematics, but the original
geometric Fay differential must still supply the uniform Cauchy
coefficient estimate and identification of its limiting germ
with the series. Those are not smuggled into definitions.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

open Filter

/-- The actual Fay Laurent specialization expressed as a
convergent sum where a coefficient bound is known. Its values
outside the disk are not claimed to represent an analytic germ. -/
noncomputable def fayOppositeLaurentSum
    (a b : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, fayOppositeTaylorCoeff a b n * z ^ n

/-- Exact Weierstrass geometric majorant for the coefficients
of the opposite-branch Laurent series, with real radius R. -/
theorem fayOppositeLaurent_summable_of_coeff_bound
    (a b : ℕ → ℂ) (M R : ℝ)
    (hM : 0 ≤ M) (hR : 0 < R)
    (hCoeff : ∀ n : ℕ,
      ‖fayOppositeTaylorCoeff a b n‖ ≤ M * R⁻¹ ^ n)
    (z : ℂ) (hz : ‖z‖ < R) :
    Summable (fun n : ℕ =>
      fayOppositeTaylorCoeff a b n * z ^ n) := by
  let q : ℝ := ‖z‖ / R
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg z) hR.le
  have hq1 : q < 1 :=
    (div_lt_iff₀ hR).mpr (by simpa [q] using hz)
  have hGeom : Summable (fun n : ℕ => M * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left M
  apply Summable.of_norm_bounded hGeom
  intro n
  calc
    ‖fayOppositeTaylorCoeff a b n * z ^ n‖ =
        ‖fayOppositeTaylorCoeff a b n‖ * ‖z‖ ^ n := by
          rw [norm_mul, norm_pow]
    _ ≤ (M * R⁻¹ ^ n) * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right (hCoeff n) (pow_nonneg (norm_nonneg _) _)
    _ = M * q ^ n := by
      dsimp [q]
      rw [div_eq_mul_inv, mul_pow]
      ring

/-- The sum constructed above really is the sum of the displayed
Laurent series throughout the fixed convergence disk. -/
theorem fayOppositeLaurent_hasSum_of_coeff_bound
    (a b : ℕ → ℂ) (M R : ℝ)
    (hM : 0 ≤ M) (hR : 0 < R)
    (hCoeff : ∀ n : ℕ,
      ‖fayOppositeTaylorCoeff a b n‖ ≤ M * R⁻¹ ^ n)
    (z : ℂ) (hz : ‖z‖ < R) :
    HasSum (fun n : ℕ =>
      fayOppositeTaylorCoeff a b n * z ^ n)
      (fayOppositeLaurentSum a b z) := by
  exact (fayOppositeLaurent_summable_of_coeff_bound
    a b M R hM hR hCoeff z hz).hasSum

/-- A single positive convergence radius gives the local HasSum
premise required by the analytic germ uniqueness theorem.
No separate local-series-convergence hypothesis is supplied. -/
theorem fayOppositeLaurent_local_hasSum_of_coeff_bound
    (a b : ℕ → ℂ) (M R : ℝ)
    (hM : 0 ≤ M) (hR : 0 < R)
    (hCoeff : ∀ n : ℕ,
      ‖fayOppositeTaylorCoeff a b n‖ ≤ M * R⁻¹ ^ n) :
    ∀ᶠ z in nhds (0 : ℂ),
      HasSum (fun n : ℕ =>
        fayOppositeTaylorCoeff a b n * z ^ n)
        (fayOppositeLaurentSum a b z) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR]
    with z hz
  apply fayOppositeLaurent_hasSum_of_coeff_bound
    a b M R hM hR hCoeff z
  simpa [Metric.mem_ball, dist_zero_right] using hz

/-- The exact remaining geometric seam, with the series convergence
now derived rather than postulated:

  (1) Fay/Cauchy coefficient bound on a fixed disk;
  (2) the limiting normalized opposite-branch differential germ
      agrees locally with the constructed convergent Laurent sum;
  (3) that original limiting differential vanishes on this branch.

These yield ALL Wentworth analytic divisibility relations. -/
theorem fay_analytic_quotients_from_bounded_Laurent_germ
    (a b : ℕ → ℂ → ℂ)
    (ha : ∀ n, AnalyticAt ℂ (a n) 0)
    (hb : ∀ n, AnalyticAt ℂ (b n) 0)
    (M R : ℝ) (hM : 0 ≤ M) (hR : 0 < R)
    (hCoeff : ∀ n : ℕ,
      ‖fayOppositeTaylorCoeff
        (fun k => a k 0) (fun k => b k 0) n‖ ≤
          M * R⁻¹ ^ n)
    (F : ℂ → ℂ)
    (hGerm : F =ᶠ[nhds (0 : ℂ)]
      fayOppositeLaurentSum
        (fun k => a k 0) (fun k => b k 0))
    (hVanishing : F =ᶠ[nhds (0 : ℂ)] 0) :
    ∃ (h : ℂ → ℂ) (q : ℕ → ℂ → ℂ),
      AnalyticAt ℂ h 0 ∧
      (∀ n, AnalyticAt ℂ (q n) 0) ∧
      (∀ t : ℂ, t ≠ 0 → h t = b 0 t / t) ∧
      (∀ (n : ℕ) (t : ℂ), t ≠ 0 →
        q n t = (a n t - b (n + 1) t) / t) := by
  have hSum := fayOppositeLaurent_local_hasSum_of_coeff_bound
    (fun k => a k 0) (fun k => b k 0) M R
    hM hR hCoeff
  have hOriginal : ∀ᶠ z in nhds (0 : ℂ),
      HasSum (fun n : ℕ =>
        fayOppositeTaylorCoeff
          (fun k => a k 0) (fun k => b k 0) n * z ^ n)
        (F z) := by
    filter_upwards [hSum, hGerm] with z hs heq
    rw [heq]
    exact hs
  exact fay_analytic_quotients_of_local_Laurent_sum
    a b ha hb F hOriginal hVanishing

end ArithCoh.Archimedean.WentworthReverse
end
