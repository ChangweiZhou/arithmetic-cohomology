module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! **Port log (E lane, M20a).** Ported from `origin/jorgenson/branch` commit
`8d3760cf7fdd46379347272ee126de1cbab99e35`, file `RequestProject/Jorgenson/ForwardJacobiQBinomial.lean`.
Changes: namespace `ArithCoh.Jorgenson.ForwardJacobi` ↦ `ArithCoh.Faltings.Elliptic.JacobiPort`,
import paths renamed accordingly.
Proofs are otherwise byte-identical. -/

/-!
# Gaussian binomial coefficients and Rothe's q-binomial identity

Input for the Jacobi triple product. Over any commutative semiring,

  [n+1, k+1]_x = x^{k+1} [n, k+1]_x + [n, k]_x,   [n,0]_x = 1,  [0,k+1]_x = 0,

and Rothe's identity holds:

  ∏_{i<n} (1 + x^i t) = Σ_{k ≤ n} [n,k]_x x^{k(k-1)/2} t^k.

Over a commutative ring the closed form
  [a+b, a]_x (x;x)_a (x;x)_b = (x;x)_{a+b},   (x;x)_n = ∏_{i<n} (1 - x^{i+1}),
holds, and for 0 ≤ y < 1 one has the uniform real bound
  [a+b, a]_y ≤ exp(2y/(1-y)²),
while ‖[n,k]_x‖ ≤ [n,k]_{‖x‖} over a normed ring.
-/

@[expose] public noncomputable section

open Finset

namespace ArithCoh.Faltings.Elliptic.JacobiPort

variable {R : Type*} [CommSemiring R]

/-- Gaussian binomial coefficient via the q-Pascal recursion. -/
def qBinom (x : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => x ^ (k + 1) * qBinom x n (k + 1) + qBinom x n k

@[simp] theorem qBinom_zero_right (x : R) (n : ℕ) : qBinom x n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem qBinom_zero_succ (x : R) (k : ℕ) : qBinom x 0 (k + 1) = 0 := rfl

theorem qBinom_succ_succ (x : R) (n k : ℕ) :
    qBinom x (n + 1) (k + 1) = x ^ (k + 1) * qBinom x n (k + 1) + qBinom x n k := rfl

theorem qBinom_of_lt (x : R) : ∀ {n k : ℕ}, n < k → qBinom x n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
      rw [qBinom_succ_succ, qBinom_of_lt x (by omega : n < k + 1),
        qBinom_of_lt x (by omega : n < k)]
      simp

theorem qBinom_self (x : R) : ∀ n : ℕ, qBinom x n n = 1
  | 0 => rfl
  | n + 1 => by
      rw [qBinom_succ_succ, qBinom_of_lt x (Nat.lt_succ_self n), qBinom_self x n]
      simp

/-- Rothe's q-binomial identity. -/
theorem qBinom_rothe (x : R) : ∀ (n : ℕ) (t : R),
    ∏ i ∈ range n, (1 + x ^ i * t) =
      ∑ k ∈ range (n + 1), qBinom x n k * x ^ (k.choose 2) * t ^ k
  | 0, t => by simp
  | n + 1, t => by
      rw [prod_range_succ', pow_zero, one_mul]
      have hshift : ∏ i ∈ range n, (1 + x ^ (i + 1) * t) =
          ∏ i ∈ range n, (1 + x ^ i * (x * t)) := by
        refine prod_congr rfl (fun i _ => ?_)
        ring
      rw [hshift, qBinom_rothe x n (x * t)]
      -- right-hand side: peel off k = 0 and apply Pascal
      rw [sum_range_succ' (fun k => qBinom x (n + 1) k * x ^ (k.choose 2) * t ^ k)]
      simp only [qBinom_succ_succ, qBinom_zero_right, Nat.choose_zero_succ, pow_zero,
        mul_one]
      -- left-hand side expansion
      rw [sum_mul]
      have hA : ∀ k ∈ range (n + 1),
          qBinom x n k * x ^ (k.choose 2) * (x * t) ^ k * (1 + t) =
            qBinom x n k * x ^ ((k + 1).choose 2) * t ^ k +
              qBinom x n k * x ^ ((k + 1).choose 2) * t ^ (k + 1) := by
        intro k _
        rw [Nat.choose_succ_succ', Nat.choose_one_right, pow_add, mul_pow, pow_succ]
        ring
      rw [sum_congr rfl hA, sum_add_distrib]
      -- split the first sum at k = 0
      rw [sum_range_succ' (fun k => qBinom x n k * x ^ ((k + 1).choose 2) * t ^ k)]
      simp only [qBinom_zero_right, zero_add, Nat.choose_one_right, pow_one,
        Nat.choose_self, pow_zero, mul_one]
      -- the first sum, top term k = n has qBinom n (n+1) = 0
      have hB : ∑ k ∈ range n, qBinom x n (k + 1) * x ^ ((k + 1 + 1).choose 2) * t ^ (k + 1) =
          ∑ k ∈ range (n + 1), x ^ (k + 1) * qBinom x n (k + 1) * x ^ ((k + 1).choose 2) *
            t ^ (k + 1) := by
        rw [sum_range_succ, qBinom_of_lt x (Nat.lt_succ_self n)]
        simp only [mul_zero, zero_mul, add_zero]
        refine sum_congr rfl (fun k _ => ?_)
        rw [show (k + 1 + 1).choose 2 = (k + 1).choose 2 + (k + 1) by
          rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring, pow_add]
        ring
      rw [hB]
      have hC : ∑ k ∈ range (n + 1),
          (x ^ (k + 1) * qBinom x n (k + 1) + qBinom x n k) * x ^ ((k + 1).choose 2) *
            t ^ (k + 1) =
          ∑ k ∈ range (n + 1), x ^ (k + 1) * qBinom x n (k + 1) * x ^ ((k + 1).choose 2) *
              t ^ (k + 1) +
            ∑ k ∈ range (n + 1), qBinom x n k * x ^ ((k + 1).choose 2) * t ^ (k + 1) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl (fun k _ => ?_)
        ring
      rw [hC]
      try simp only [show Nat.choose 1 2 = 0 from rfl, pow_zero]
      ring

/-- The q-Pochhammer symbol (x;x)_n = ∏_{i<n} (1 - x^{i+1}). -/
def qPoch {S : Type*} [CommRing S] (x : S) (n : ℕ) : S :=
  ∏ i ∈ range n, (1 - x ^ (i + 1))

theorem qPoch_succ {S : Type*} [CommRing S] (x : S) (n : ℕ) :
    qPoch x (n + 1) = qPoch x n * (1 - x ^ (n + 1)) := by
  unfold qPoch; rw [prod_range_succ]

/-- Closed form of the Gaussian binomial. -/
theorem qBinom_closed {S : Type*} [CommRing S] (x : S) :
    ∀ (s a b : ℕ), a + b = s →
      qBinom x (a + b) a * qPoch x a * qPoch x b = qPoch x (a + b)
  | 0, a, b, h => by
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      simp [qPoch]
  | s + 1, 0, b, _ => by simp [qPoch]
  | s + 1, a + 1, 0, _ => by
      rw [add_zero, qBinom_self]
      simp [qPoch]
  | s + 1, a + 1, b + 1, h => by
      have h1 := qBinom_closed x s (a + 1) b (by omega)
      have h2 := qBinom_closed x s a (b + 1) (by omega)
      have hab : a + 1 + b = a + (b + 1) := by ring
      rw [hab] at h1
      rw [show a + 1 + (b + 1) = (a + (b + 1)) + 1 by ring, qBinom_succ_succ,
        qPoch_succ x (a + (b + 1))]
      have e1 := qPoch_succ x a
      have e2 := qPoch_succ x b
      calc (x ^ (a + 1) * qBinom x (a + (b + 1)) (a + 1) + qBinom x (a + (b + 1)) a) *
            qPoch x (a + 1) * qPoch x (b + 1)
          = x ^ (a + 1) * (qBinom x (a + (b + 1)) (a + 1) * qPoch x (a + 1) * qPoch x b) *
              (1 - x ^ (b + 1)) +
            (qBinom x (a + (b + 1)) a * qPoch x a * qPoch x (b + 1)) *
              (1 - x ^ (a + 1)) := by rw [e1, e2]; ring
        _ = x ^ (a + 1) * qPoch x (a + (b + 1)) * (1 - x ^ (b + 1)) +
            qPoch x (a + (b + 1)) * (1 - x ^ (a + 1)) := by rw [h1, h2]
        _ = qPoch x (a + (b + 1)) * (1 - x ^ (a + (b + 1) + 1)) := by
            rw [show a + (b + 1) + 1 = (a + 1) + (b + 1) by ring, pow_add]
            ring

theorem qBinom_closed' {S : Type*} [CommRing S] (x : S) (a b : ℕ) :
    qBinom x (a + b) a * qPoch x a * qPoch x b = qPoch x (a + b) :=
  qBinom_closed x (a + b) a b rfl

/-- Gaussian binomials of a nonnegative real are nonnegative. -/
theorem qBinom_nonneg {y : ℝ} (hy : 0 ≤ y) : ∀ n k : ℕ, 0 ≤ qBinom y n k
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | n + 1, k + 1 => by
      rw [qBinom_succ_succ]
      have := qBinom_nonneg hy n (k + 1)
      have := qBinom_nonneg hy n k
      positivity

/-- Norm domination by the real Gaussian binomial of the norm. -/
theorem norm_qBinom_le {S : Type*} [NormedCommRing S] [NormOneClass S] (x : S) :
    ∀ n k : ℕ, ‖qBinom x n k‖ ≤ qBinom ‖x‖ n k
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | n + 1, k + 1 => by
      rw [qBinom_succ_succ, qBinom_succ_succ]
      calc ‖x ^ (k + 1) * qBinom x n (k + 1) + qBinom x n k‖
          ≤ ‖x ^ (k + 1) * qBinom x n (k + 1)‖ + ‖qBinom x n k‖ := norm_add_le _ _
        _ ≤ ‖x‖ ^ (k + 1) * ‖qBinom x n (k + 1)‖ + ‖qBinom x n k‖ := by
            gcongr
            exact (norm_mul_le _ _).trans (by gcongr; exact norm_pow_le _ _)
        _ ≤ ‖x‖ ^ (k + 1) * qBinom ‖x‖ n (k + 1) + qBinom ‖x‖ n k := by
            gcongr
            · exact norm_qBinom_le x n (k + 1)
            · exact norm_qBinom_le x n k

/-- A factor 1 - u, 0 ≤ u ≤ y < 1, is at least exp(-u/(1-y)). -/
theorem one_sub_ge_exp {u y : ℝ} (hu : 0 ≤ u) (huy : u ≤ y) (hy : y < 1) :
    Real.exp (-(u / (1 - y))) ≤ 1 - u := by
  have hpos : 0 < 1 - u := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have h1 : -(u / (1 - y)) ≤ 1 - (1 - u)⁻¹ := by
    have : 1 - (1 - u)⁻¹ = -(u / (1 - u)) := by field_simp; ring
    rw [this, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hu (by linarith) (by linarith)
  calc Real.exp (-(u / (1 - y))) ≤ Real.exp (Real.log (1 - u)) :=
        Real.exp_le_exp.mpr (h1.trans hlog)
    _ = 1 - u := Real.exp_log hpos

/-- Uniform positive lower bound for the real q-Pochhammer symbol. -/
theorem qPoch_ge {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (n : ℕ) :
    Real.exp (-(y / (1 - y) ^ 2)) ≤ qPoch y n := by
  have hfac : ∀ i ∈ range n, Real.exp (-(y ^ (i + 1) / (1 - y))) ≤ 1 - y ^ (i + 1) := by
    intro i _
    refine one_sub_ge_exp (by positivity) ?_ hy1
    calc y ^ (i + 1) ≤ y ^ 1 := pow_le_pow_of_le_one hy0 hy1.le (by omega)
      _ = y := pow_one y
  have hprod : ∏ i ∈ range n, Real.exp (-(y ^ (i + 1) / (1 - y))) ≤ qPoch y n :=
    prod_le_prod (fun i _ => (Real.exp_pos _).le) hfac
  rw [← Real.exp_sum] at hprod
  refine le_trans (Real.exp_le_exp.mpr ?_) hprod
  rw [sum_neg_distrib, neg_le_neg_iff]
  have hgeom : ∑ i ∈ range n, y ^ (i + 1) ≤ y / (1 - y) := by
    have h := geom_sum_eq (x := y) (by linarith : y ≠ 1) n
    have hs : ∑ i ∈ range n, y ^ (i + 1) = y * ∑ i ∈ range n, y ^ i := by
      rw [mul_sum]; refine sum_congr rfl (fun i _ => ?_); ring
    rw [hs, h]
    have hden : 0 < 1 - y := by linarith
    have hyn : 0 ≤ y ^ n := by positivity
    have hq : (y ^ n - 1) / (y - 1) = (1 - y ^ n) / (1 - y) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [hq, mul_div_assoc', div_le_div_iff_of_pos_right hden]
    nlinarith
  have hden : 0 < 1 - y := by linarith
  calc ∑ i ∈ range n, y ^ (i + 1) / (1 - y)
      = (∑ i ∈ range n, y ^ (i + 1)) * (1 - y)⁻¹ := by
        simp_rw [div_eq_mul_inv]; rw [Finset.sum_mul]
    _ ≤ (y / (1 - y)) * (1 - y)⁻¹ := by
        gcongr
    _ = y / (1 - y) ^ 2 := by
        field_simp

theorem qPoch_le_one {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (n : ℕ) : qPoch y n ≤ 1 := by
  unfold qPoch
  apply prod_le_one
  · intro i _
    have : y ^ (i + 1) ≤ 1 := pow_le_one₀ hy0 hy1.le
    linarith
  · intro i _
    have : 0 ≤ y ^ (i + 1) := by positivity
    linarith

/-- Uniform bound on real Gaussian binomials for 0 ≤ y < 1. -/
theorem qBinom_le_bound {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (a b : ℕ) :
    qBinom y (a + b) a ≤ Real.exp (2 * (y / (1 - y) ^ 2)) := by
  have ha := qPoch_ge hy0 hy1 a
  have hb := qPoch_ge hy0 hy1 b
  have hab := qPoch_le_one hy0 hy1 (a + b)
  have hc := qBinom_closed' y a b
  have hea : 0 < Real.exp (-(y / (1 - y) ^ 2)) := Real.exp_pos _
  have hpa : 0 < qPoch y a := lt_of_lt_of_le hea ha
  have hpb : 0 < qPoch y b := lt_of_lt_of_le hea hb
  have hq := qBinom_nonneg hy0 (a + b) a
  have hprod : qBinom y (a + b) a * (Real.exp (-(y / (1 - y) ^ 2)) *
      Real.exp (-(y / (1 - y) ^ 2))) ≤ 1 := by
    calc qBinom y (a + b) a * (Real.exp (-(y / (1 - y) ^ 2)) *
          Real.exp (-(y / (1 - y) ^ 2)))
        ≤ qBinom y (a + b) a * (qPoch y a * qPoch y b) := by gcongr
      _ = qPoch y (a + b) := by rw [← hc]; ring
      _ ≤ 1 := hab
  rw [← Real.exp_add] at hprod
  have hexp : Real.exp (2 * (y / (1 - y) ^ 2)) * Real.exp (-(y / (1 - y) ^ 2) +
      -(y / (1 - y) ^ 2)) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  calc qBinom y (a + b) a
      = qBinom y (a + b) a * Real.exp (-(y / (1 - y) ^ 2) + -(y / (1 - y) ^ 2)) *
          Real.exp (2 * (y / (1 - y) ^ 2)) := by
        rw [mul_assoc, mul_comm (Real.exp _) (Real.exp (2 * _)), hexp, mul_one]
    _ ≤ 1 * Real.exp (2 * (y / (1 - y) ^ 2)) := by gcongr
    _ = Real.exp (2 * (y / (1 - y) ^ 2)) := one_mul _

end ArithCoh.Faltings.Elliptic.JacobiPort
