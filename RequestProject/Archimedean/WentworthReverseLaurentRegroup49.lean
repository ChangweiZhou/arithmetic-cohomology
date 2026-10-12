module

public import RequestProject.Archimedean.WentworthReverseLaurentDivision49
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

/-!
# Wentworth 2008 Lemma 4.9: exact finite Laurent regrouping

This is the nonasymptotic coefficient algebra between equations
(4.15)-(4.17) and (4.10). It must hold at each finite truncation
BEFORE we can pass to the normally convergent infinite series.

We keep all factors 2^(n+1), the sign of g, the factor t^2/z^2,
and the isolated b_0/z mode.

The q_n below are not assumptions of analyticity: the preceding file
constructs them from the analytic a_n,b_n and the relations at t=0.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthReverse

/-- The x-coordinate in Fay's node smoothing (4.16), up to a factor 2. -/
def fayCoordinateSum (t z : ℂ) : ℂ := z + t / z

/-- The exact regrouping of the pair a_n and b_(n+1) from Fay's
two Laurent series, with the f_n and g_n coefficients of Wentworth
page 348. -/
theorem fay_mode_regroup
    (a b q t z : ℂ) (n : ℕ)
    (hz : z ≠ 0) (hab : a - b = t * q) :
    (a / (2 : ℂ) ^ (n + 1)) * (1 - t / z ^ 2) *
        (fayCoordinateSum t z) ^ n +
      (b / (2 : ℂ) ^ (n + 1)) *
        ((fayCoordinateSum t z) ^ (n + 1) / z) =
      ((a + b) / (2 : ℂ) ^ (n + 1)) *
        (fayCoordinateSum t z) ^ n -
      (t ^ 2 / z ^ 2) * (q / (2 : ℂ) ^ (n + 1)) *
        (fayCoordinateSum t z) ^ n := by
  have hx : fayCoordinateSum t z / z = 1 + t / z ^ 2 := by
    unfold fayCoordinateSum
    field_simp [hz]
    ring
  have hpow :
      (fayCoordinateSum t z) ^ (n + 1) / z =
        (1 + t / z ^ 2) * (fayCoordinateSum t z) ^ n := by
    rw [pow_succ, ← hx]
    simp only [div_eq_mul_inv]
    ring
  rw [hpow]
  have ha : a = b + t * q := by
    linear_combination hab
  rw [ha]
  simp only [div_eq_mul_inv]
  ring

/-- Exact truncated form of Fay's local coefficient (4.15)
after the coordinate change (4.16). The b0/z term is kept
separate; the remaining b_(n+1) terms pair with the a_n terms. -/
def fayFiniteLaurentPlus
    (a b : ℕ → ℂ) (t z : ℂ) (N : ℕ) : ℂ :=
  b 0 / z +
    ∑ n ∈ Finset.range N,
      ((a n / (2 : ℂ) ^ (n + 1)) * (1 - t / z ^ 2) *
          (fayCoordinateSum t z) ^ n +
        (b (n + 1) / (2 : ℂ) ^ (n + 1)) *
          ((fayCoordinateSum t z) ^ (n + 1) / z))

/-- The finite W08 (4.10) normal form with analytic quotient
coefficients q_n = (a_n-b_(n+1))/t. This is a genuine finite
sum, not the claimed entire infinite analytic function f or g. -/
def fayFiniteNormalPlus
    (a b q : ℕ → ℂ) (h t z : ℂ) (N : ℕ) : ℂ :=
  (t / z) * h +
    ∑ n ∈ Finset.range N,
      (((a n + b (n + 1)) / (2 : ℂ) ^ (n + 1)) *
          (fayCoordinateSum t z) ^ n -
        (t ^ 2 / z ^ 2) * (q n / (2 : ℂ) ^ (n + 1)) *
          (fayCoordinateSum t z) ^ n)

/-- Exact coefficient-level bridge, uniformly in every finite
truncation N and for every nonzero plumbing coordinate z. -/
theorem fay_finite_normal_form
    (a b q : ℕ → ℂ) (h t z : ℂ) (N : ℕ)
    (hz : z ≠ 0) (hb : b 0 = t * h)
    (hq : ∀ n, a n - b (n + 1) = t * q n) :
    fayFiniteLaurentPlus a b t z N =
      fayFiniteNormalPlus a b q h t z N := by
  have hsum : (∑ n ∈ Finset.range N,
      ((a n / (2 : ℂ) ^ (n + 1)) * (1 - t / z ^ 2) *
          (fayCoordinateSum t z) ^ n +
        (b (n + 1) / (2 : ℂ) ^ (n + 1)) *
          ((fayCoordinateSum t z) ^ (n + 1) / z))) =
      (∑ n ∈ Finset.range N,
        (((a n + b (n + 1)) / (2 : ℂ) ^ (n + 1)) *
            (fayCoordinateSum t z) ^ n -
          (t ^ 2 / z ^ 2) * (q n / (2 : ℂ) ^ (n + 1)) *
            (fayCoordinateSum t z) ^ n)) := by
    apply Finset.sum_congr rfl
    intro n _
    exact fay_mode_regroup (a n) (b (n + 1)) (q n) t z n hz (hq n)
  unfold fayFiniteLaurentPlus fayFiniteNormalPlus
  rw [hsum, hb]
  simp only [div_eq_mul_inv]
  ring

/-- The analytic Laurent coefficients and Fay's zero-order
relations produce the entire family of exact finite normal
forms. No theorem of analytic convergence of the infinite sums
is concealed in this statement. -/
theorem fay_finite_normal_forms_of_analytic_coefficients
    (a b : ℕ → ℂ → ℂ)
    (ha : ∀ n, AnalyticAt ℂ (a n) 0)
    (hb : ∀ n, AnalyticAt ℂ (b n) 0)
    (hb0 : b 0 0 = 0)
    (hmatch : ∀ n, a n 0 = b (n + 1) 0) :
    ∃ (h : ℂ → ℂ) (q : ℕ → ℂ → ℂ),
      AnalyticAt ℂ h 0 ∧
      (∀ n, AnalyticAt ℂ (q n) 0) ∧
      (∀ (t z : ℂ) (N : ℕ), z ≠ 0 →
        fayFiniteLaurentPlus (fun n => a n t) (fun n => b n t) t z N =
          fayFiniteNormalPlus
            (fun n => a n t) (fun n => b n t)
            (fun n => q n t) (h t) t z N) := by
  obtain ⟨h, q, hAnalytic, hbFactor, hq⟩ :=
    laurent_coefficient_divisibility a b ha hb hb0 hmatch
  refine ⟨h, q, hAnalytic, (fun n => (hq n).1), ?_⟩
  intro t z N hz
  exact fay_finite_normal_form
    (fun n => a n t) (fun n => b n t) (fun n => q n t)
    (h t) t z N hz (hbFactor t) (fun n => (hq n).2 t)

end ArithCoh.Archimedean.WentworthReverse
end
