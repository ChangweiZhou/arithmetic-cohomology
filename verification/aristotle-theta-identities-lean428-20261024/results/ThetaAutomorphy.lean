module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Exact theta series automorphy (standalone, Lean/Mathlib 4.28 scratch check)

For a normed field `K` and units `q u : Kˣ`:

* `e n = n * (n + 1) / 2` (integer division; exact since `n * (n + 1)` is even),
* `theta q u = ∑' n : ℤ, (q : K) ^ e n * (u : K) ^ n`,
* `doubled p u = (u : K) * theta (p ^ 2) (-(u ^ 2))` (half-period `p`, series parameter
  `q = p ^ 2`).

Main results:

* `two_mul_e`, `e_add` : `2 * e n = n * (n + 1)`, `e (m + n) = e m + e n + m * n`.
* `theta_shift` : `theta q (q ^ m * u) = ((q : K) ^ e m * (u : K) ^ m)⁻¹ * theta q u`
  for every `m : ℤ`.
* `doubled_shift` : `doubled p (p ^ m * u) =
  (-1) ^ m * (p : K) ^ (-(m * m)) * (u : K) ^ (-2 * m) * doubled p u` for every `m : ℤ`.
* `doubled_neg` : `doubled p (-u) = -doubled p u`.
* `doubled_shift_zero`, `doubled_shift_one`, `doubled_shift_two`,
  `doubled_shift_neg_one`.

No summability hypothesis is needed: `tsum` reindexing along the bijection
`Equiv.addRight m` (`Equiv.tsum_eq`) and pulling a constant out of a `tsum` in a division
ring (`tsum_mul_left`) both hold unconditionally in Mathlib (if the series is not summable,
both sides are `0` by the `tsum` convention).  Consequently these are identities of the
`tsum`-defined scalars; for `‖q‖ < 1` the series converge absolutely, but convergence is not
used and not asserted here.  All powers with integer exponents are `zpow`.
-/

@[expose] public section

namespace IutBridge428.ThetaAutomorphy

/-- The triangular exponent `e n = n (n + 1) / 2`. -/
def e (n : ℤ) : ℤ := n * (n + 1) / 2

theorem two_mul_e (n : ℤ) : 2 * e n = n * (n + 1) := by
  unfold e
  exact Int.mul_ediv_cancel' (Int.even_mul_succ_self n).two_dvd

theorem e_add (m n : ℤ) : e (m + n) = e m + e n + m * n := by
  have h1 := two_mul_e (m + n)
  have h2 := two_mul_e m
  have h3 := two_mul_e n
  have : 2 * e (m + n) = 2 * (e m + e n + m * n) := by linear_combination h1 - h2 - h3
  omega

theorem e_zero : e 0 = 0 := by decide

theorem e_one : e 1 = 1 := by decide

theorem e_two : e 2 = 3 := by decide

theorem e_neg_one : e (-1) = 0 := by decide

variable {K : Type*} [NormedField K]

/-- The theta series `∑' n : ℤ, q ^ e(n) * u ^ n`. -/
noncomputable def theta (q u : Kˣ) : K := ∑' n : ℤ, (q : K) ^ e n * (u : K) ^ n

/-- The doubled theta function with half-period `p`: `u * theta (p ^ 2) (-(u ^ 2))`. -/
noncomputable def doubled (p u : Kˣ) : K := (u : K) * theta (p ^ 2) (-(u ^ 2))

/-- Termwise identity behind the automorphy: the `n`-th term at `q ^ m * u` equals the
constant `(q ^ e m * u ^ m)⁻¹` times the `(n + m)`-th term at `u`. -/
theorem theta_term_shift (q u : Kˣ) (m n : ℤ) :
    (q : K) ^ e n * ((q ^ m * u : Kˣ) : K) ^ n =
      ((q : K) ^ e m * (u : K) ^ m)⁻¹ * ((q : K) ^ e (n + m) * (u : K) ^ (n + m)) := by
  have hq : (q : K) ≠ 0 := q.ne_zero
  have hu : (u : K) ≠ 0 := u.ne_zero
  push_cast
  rw [e_add, mul_zpow, ← zpow_mul, zpow_add₀ hq, zpow_add₀ hq, zpow_add₀ hu]
  field_simp
  ring_nf

/-- Exact automorphy of the theta series under `u ↦ q ^ m * u`, for every `m : ℤ`,
proved by reindexing the `tsum` along `n ↦ n + m`. -/
theorem theta_shift (q u : Kˣ) (m : ℤ) :
    theta q (q ^ m * u) = ((q : K) ^ e m * (u : K) ^ m)⁻¹ * theta q u := by
  unfold theta
  simp_rw [theta_term_shift q u m]
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.addRight m).tsum_eq (fun n => (q : K) ^ e n * (u : K) ^ n)

/-- Automorphy of the doubled theta function under `u ↦ p ^ m * u`, for every `m : ℤ`. -/
theorem doubled_shift (p u : Kˣ) (m : ℤ) :
    doubled p (p ^ m * u) =
      (-1 : K) ^ m * (p : K) ^ (-(m * m)) * (u : K) ^ (-2 * m) * doubled p u := by
  have hp : (p : K) ≠ 0 := p.ne_zero
  have hu : (u : K) ≠ 0 := u.ne_zero
  have harg : -((p ^ m * u) ^ 2) = (p ^ 2) ^ m * (-(u ^ 2)) := by
    ext
    push_cast
    rw [mul_pow, ← zpow_natCast ((p : K) ^ m), ← zpow_mul, ← zpow_natCast (p : K) 2,
      ← zpow_mul, mul_comm m]
    ring
  unfold doubled
  rw [harg, theta_shift]
  have he := two_mul_e m
  push_cast
  have key : (p : K) ^ m * ((((p : K) ^ 2) ^ e m * (-(u : K) ^ 2) ^ m))⁻¹ =
      (-1 : K) ^ m * (p : K) ^ (-(m * m)) * (u : K) ^ (-2 * m) := by
    have h1 : (((p : K) ^ 2) ^ e m) = (p : K) ^ (m * (m + 1)) := by
      rw [← he, ← zpow_natCast, ← zpow_mul]; norm_num
    have h2 : (-(u : K) ^ 2) ^ m = (-1 : K) ^ m * (u : K) ^ (2 * m) := by
      rw [neg_eq_neg_one_mul, mul_zpow, ← zpow_natCast, ← zpow_mul]; norm_num
    rw [h1, h2]
    have hm1 : ((-1 : K) ^ m) ≠ 0 := zpow_ne_zero _ (by norm_num)
    have e1 : (p : K) ^ (m * (m + 1)) = (p : K) ^ m * (p : K) ^ (m * m) := by
      rw [← zpow_add₀ hp]; ring_nf
    have e2 : (p : K) ^ (-(m * m)) = ((p : K) ^ (m * m))⁻¹ := zpow_neg _ _
    have e3 : (u : K) ^ (-2 * m) = ((u : K) ^ (2 * m))⁻¹ := by
      rw [← zpow_neg]; ring_nf
    have e4 : ((-1 : K) ^ m)⁻¹ = (-1 : K) ^ m := by
      rw [← inv_zpow, inv_neg, inv_one]
    rw [e1, e2, e3, mul_inv, mul_inv, mul_inv, e4]
    field_simp
  calc (p : K) ^ m * (u : K) *
        ((((p : K) ^ 2) ^ e m * (-(u : K) ^ 2) ^ m)⁻¹ * theta (p ^ 2) (-(u ^ 2)))
      = ((p : K) ^ m * ((((p : K) ^ 2) ^ e m * (-(u : K) ^ 2) ^ m))⁻¹) *
          ((u : K) * theta (p ^ 2) (-(u ^ 2))) := by ring
    _ = _ := by rw [key]

/-- The doubled theta function is odd in `u`. -/
theorem doubled_neg (p u : Kˣ) : doubled p (-u) = -doubled p u := by
  unfold doubled
  rw [neg_sq]
  push_cast
  ring

theorem doubled_shift_zero (p u : Kˣ) : doubled p (p ^ (0 : ℤ) * u) = doubled p u := by
  simp

/-- `m = 1`: the factor is `-p⁻¹ * u⁻²`. -/
theorem doubled_shift_one (p u : Kˣ) :
    doubled p (p ^ (1 : ℤ) * u) = -((p : K)⁻¹ * ((u : K) ^ 2)⁻¹) * doubled p u := by
  rw [doubled_shift]
  congr 1
  simp only [zpow_one, mul_one, zpow_neg]
  field_simp

/-- `m = 2`: the factor is `p⁻⁴ * u⁻⁴`. -/
theorem doubled_shift_two (p u : Kˣ) :
    doubled p (p ^ (2 : ℤ) * u) = (((p : K) ^ 4)⁻¹ * ((u : K) ^ 4)⁻¹) * doubled p u := by
  rw [doubled_shift]
  congr 1
  rw [show (-((2 : ℤ) * 2)) = -(4 : ℕ) by norm_num, show (-2 : ℤ) * 2 = -(4 : ℕ) by norm_num,
    zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
  ring

/-- A negative shift, `m = -1`: the factor is `-p⁻¹ * u²`. -/
theorem doubled_shift_neg_one (p u : Kˣ) :
    doubled p (p ^ (-1 : ℤ) * u) = -((p : K)⁻¹ * (u : K) ^ 2) * doubled p u := by
  rw [doubled_shift]
  congr 1
  rw [show (-((-1 : ℤ) * -1)) = -1 by norm_num, show (-2 : ℤ) * -1 = (2 : ℕ) by norm_num,
    zpow_natCast, zpow_neg_one, zpow_neg_one]
  field_simp

end IutBridge428.ThetaAutomorphy
