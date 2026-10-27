import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Order.Filter.AtTopBot.Interval
import Iut.SourceFaithful.Algebra.AristotleTask1

/-!
# Jacobi triple product over a complete ultrametric field (shared core)

Pinned theta (reused from `GateAKernels.Task1.theta`, not redefined):
`θ_t(z) = ∑_{n ∈ ℤ} t^(n(n+1)/2) z^n`.
-/

noncomputable section

namespace GateAKernels.ThetaTriple

open Filter Topology Finset

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-! ### Ultrametric product estimates -/

theorem norm_sub_le_max_ultra (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]; simpa using IsUltrametricDist.norm_add_le_max x (-y)

theorem norm_one_add_of_norm_lt_one {x : K} (hx : ‖x‖ < 1) : ‖1 + x‖ = 1 := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simp; exact hx.ne')]
  simp [hx.le]

theorem norm_prod_one_add {a : ℕ → K} (s : Finset ℕ) (ha : ∀ m ∈ s, ‖a m‖ < 1) :
    ‖∏ m ∈ s, (1 + a m)‖ = 1 := by
  rw [norm_prod]
  exact Finset.prod_eq_one (fun m hm => norm_one_add_of_norm_lt_one (ha m hm))

theorem norm_partialProd_sub {a : ℕ → K} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha : ∀ m, ‖a m‖ ≤ r ^ (m + 1)) (N : ℕ) :
    ∀ M, N ≤ M → ‖∏ m ∈ range M, (1 + a m) - ∏ m ∈ range N, (1 + a m)‖ ≤ r ^ (N + 1) := by
  have hlt : ∀ m, ‖a m‖ < 1 := fun m => (ha m).trans_lt (pow_lt_one₀ hr0 hr1 (by omega))
  intro M hNM
  induction M, hNM using Nat.le_induction with
  | base => simp [pow_nonneg hr0]
  | succ M hNM ih =>
    rw [prod_range_succ, show (∏ m ∈ range M, (1 + a m)) * (1 + a M) - ∏ m ∈ range N, (1 + a m)
      = (∏ m ∈ range M, (1 + a m) - ∏ m ∈ range N, (1 + a m)) +
        (∏ m ∈ range M, (1 + a m)) * a M by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ?_)
    rw [norm_mul, norm_prod_one_add _ (fun m _ => hlt m), one_mul]
    exact (ha M).trans (pow_le_pow_of_le_one hr0 hr1.le (by omega))

omit [IsUltrametricDist K] in
theorem summable_norm_of_le_geom {a : ℕ → K} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha : ∀ m, ‖a m‖ ≤ r ^ (m + 1)) : Summable (fun m => ‖a m‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ha
    ((summable_geometric_of_lt_one hr0 hr1).mul_left r |>.congr (fun m => by ring))

variable [CompleteSpace K]

omit [IsUltrametricDist K] in
theorem multipliable_one_add_of_le_geom {a : ℕ → K} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha : ∀ m, ‖a m‖ ≤ r ^ (m + 1)) : Multipliable (fun m => 1 + a m) :=
  multipliable_one_add_of_summable (summable_norm_of_le_geom hr0 hr1 ha)

omit [IsUltrametricDist K] in
theorem tendsto_partialProd {a : ℕ → K} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha : ∀ m, ‖a m‖ ≤ r ^ (m + 1)) :
    Tendsto (fun N => ∏ m ∈ range N, (1 + a m)) atTop (𝓝 (∏' m, (1 + a m))) :=
  (multipliable_one_add_of_le_geom hr0 hr1 ha).hasProd.tendsto_prod_nat

theorem norm_tprod_sub_partialProd {a : ℕ → K} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha : ∀ m, ‖a m‖ ≤ r ^ (m + 1)) (N : ℕ) :
    ‖∏' m, (1 + a m) - ∏ m ∈ range N, (1 + a m)‖ ≤ r ^ (N + 1) := by
  have h := ((tendsto_partialProd hr0 hr1 ha).sub_const (∏ m ∈ range N, (1 + a m))).norm
  exact le_of_tendsto h (eventually_atTop.2 ⟨N, fun M hM => norm_partialProd_sub hr0 hr1 ha N M hM⟩)

theorem norm_tprod_one_add {a : ℕ → K} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha : ∀ m, ‖a m‖ ≤ r ^ (m + 1)) : ‖∏' m, (1 + a m)‖ = 1 := by
  have hlt : ∀ m, ‖a m‖ < 1 := fun m => (ha m).trans_lt (pow_lt_one₀ hr0 hr1 (by omega))
  have h := (tendsto_partialProd hr0 hr1 ha).norm
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr
    (fun N => (norm_prod_one_add _ (fun m _ => hlt m)).symm))


/-! ### Euler products and Gaussian (q-)binomial coefficients -/

section Algebra

variable {R : Type*} [CommRing R]

/-- Euler partial product `(t;t)_n = ∏_{m<n} (1 - t^(m+1))`. -/
def eulerPart (t : R) (n : ℕ) : R := ∏ m ∈ range n, (1 - t ^ (m + 1))

/-- Gaussian binomial coefficient, defined by the Pascal recursion
`[n+1, k+1] = [n, k] + t^(k+1) [n, k+1]`. -/
def qbinom (t : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qbinom t n k + t ^ (k + 1) * qbinom t n (k + 1)

theorem qbinom_zero_right (t : R) (n : ℕ) : qbinom t n 0 = 1 := by
  cases n <;> rfl

theorem qbinom_succ_succ (t : R) (n k : ℕ) :
    qbinom t (n + 1) (k + 1) = qbinom t n k + t ^ (k + 1) * qbinom t n (k + 1) := rfl

theorem qbinom_eq_zero_of_lt (t : R) : ∀ (n k : ℕ), n < k → qbinom t n k = 0
  | 0, 0, h => absurd h (by omega)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (by omega)
  | n + 1, k + 1, h => by
    rw [qbinom_succ_succ, qbinom_eq_zero_of_lt t n k (by omega),
      qbinom_eq_zero_of_lt t n (k + 1) (by omega)]
    simp

theorem qbinom_self (t : R) : ∀ n : ℕ, qbinom t n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [qbinom_succ_succ, qbinom_self t n, qbinom_eq_zero_of_lt t n (n + 1) (by omega)]
    simp

theorem eulerPart_succ (t : R) (n : ℕ) : eulerPart t (n + 1) = eulerPart t n * (1 - t ^ (n + 1)) :=
  prod_range_succ _ _

/-- `[n, k] (t;t)_k (t;t)_(n-k) = (t;t)_n`. -/
theorem qbinom_mul_eulerPart (t : R) : ∀ (n k : ℕ), k ≤ n →
    qbinom t n k * eulerPart t k * eulerPart t (n - k) = eulerPart t n
  | n, 0, _ => by simp [qbinom_zero_right, eulerPart]
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, k + 1, h => by
    rcases Nat.lt_or_ge k n with hk | hk
    · have e1 := qbinom_mul_eulerPart t n k hk.le
      have e2 := qbinom_mul_eulerPart t n (k + 1) hk
      obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
      rw [show k + 1 + d - k = d + 1 by omega] at e1
      rw [show k + 1 + d - (k + 1) = d by omega] at e2
      rw [show k + 1 + d + 1 - (k + 1) = d + 1 by omega, qbinom_succ_succ, eulerPart_succ t (k + 1 + d),
        eulerPart_succ t k, ← e1]
      rw [eulerPart_succ t d] at e1 ⊢
      rw [eulerPart_succ t k] at e2
      linear_combination (t ^ (k + 1) * (1 - t ^ (d + 1))) * e2 -
        (t ^ (k + 1) * (1 - t ^ (d + 1))) * e1 + 0 * e1
    · have hkn : k = n := by omega
      subst hkn
      simp [qbinom_succ_succ, qbinom_self, qbinom_eq_zero_of_lt t k (k + 1) (by omega), eulerPart]

/-- **q-binomial theorem** `∏_{j<n} (1 + t^j x) = ∑_{k ≤ n} t^(k choose 2) [n,k] x^k`. -/
theorem qbinomial_theorem (t : R) : ∀ (n : ℕ) (x : R),
    ∏ j ∈ range n, (1 + t ^ j * x) =
      ∑ k ∈ range (n + 1), t ^ (k.choose 2) * qbinom t n k * x ^ k
  | 0, x => by simp [qbinom]
  | n + 1, x => by
    rw [prod_range_succ', pow_zero, one_mul]
    have ih := qbinomial_theorem t n (t * x)
    simp_rw [pow_succ, mul_assoc] at ih ⊢
    rw [ih]
    have hc : ∀ k : ℕ, (k + 1).choose 2 = k.choose 2 + k := fun k => by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
    rw [sum_range_succ' _ (n + 1), mul_add, mul_one, sum_mul, sum_range_succ' _ n]
    simp_rw [qbinom_succ_succ, hc]
    rw [sum_range_succ (fun k => _ * (_ * x ^ (k + 1))) n]
    simp only [qbinom_eq_zero_of_lt t n (n + 1) (by omega), qbinom_zero_right, mul_add, add_mul,
      sum_add_distrib]
    simp only [pow_add, mul_pow, pow_zero, pow_one, mul_zero, zero_mul, add_zero, Nat.choose]
    rw [sum_range_succ (fun k => t ^ k.choose 2 * (qbinom t n k * (t ^ k * x ^ k)) * x)]
    have h1 : ∑ k ∈ range n, t ^ k.choose 2 * t ^ k * (qbinom t n (k + 1) * (t ^ k * x ^ k * (t * x)))
        = ∑ k ∈ range n, t ^ k.choose 2 * t ^ k * (t ^ k * t * qbinom t n (k + 1) * (x ^ k * x)) :=
      sum_congr rfl fun k _ => by ring
    have h2 : ∑ k ∈ range n, t ^ k.choose 2 * (qbinom t n k * (t ^ k * x ^ k)) * x
        = ∑ k ∈ range n, t ^ k.choose 2 * t ^ k * (qbinom t n k * (x ^ k * x)) :=
      sum_congr rfl fun k _ => by ring
    rw [h1, h2]
    ring

end Algebra


/-! ### Finite triple product -/

/-- Triangular exponent `T(n) = n(n+1)/2` (as in the pinned theta). -/
def tri (n : ℤ) : ℤ := n * (n + 1) / 2

theorem tri_mul_two (n : ℤ) : tri n * 2 = n * (n + 1) :=
  Int.ediv_mul_cancel (even_iff_two_dvd.mp (Int.even_mul_succ_self n))

theorem choose_two_mul_two (k : ℕ) : ((k.choose 2 : ℕ) : ℤ) * 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right]; push_cast; linear_combination ih

theorem tri_sub_eq (N k : ℕ) :
    tri ((N : ℤ) - k) = (k.choose 2 : ℕ) + (N : ℤ) * (N - k) - (N.choose 2 : ℕ) := by
  have h1 := tri_mul_two ((N : ℤ) - k)
  have h2 := choose_two_mul_two k
  have h3 := choose_two_mul_two N
  have : tri ((N : ℤ) - k) * 2 = ((k.choose 2 : ℕ) + (N : ℤ) * (N - k) - (N.choose 2 : ℕ)) * 2 := by
    linear_combination h1 - h2 + h3
  exact mul_right_cancel₀ (two_ne_zero) this

section Field

variable {F : Type*} [Field F]

theorem term_identity (t z : F) (ht : t ≠ 0) (hz : z ≠ 0) (N k : ℕ) :
    t ^ (k.choose 2) * (t ^ N * z)⁻¹ ^ k * (t ^ (N.choose 2) * (t ^ N * z)⁻¹ ^ N)⁻¹ =
      t ^ tri ((N : ℤ) - k) * z ^ ((N : ℤ) - k) := by
  rw [tri_sub_eq, zpow_sub₀ ht, zpow_add₀ ht, zpow_sub₀ hz, zpow_mul, zpow_sub₀ (zpow_ne_zero _ ht)]
  simp only [zpow_natCast, inv_pow, mul_pow]
  field_simp

theorem prod_reflect_split (t z : F) (ht : t ≠ 0) (hz : z ≠ 0) (N : ℕ) :
    ∏ j ∈ range (2 * N), (1 + t ^ j * (t ^ N * z)⁻¹) =
      (t ^ (N.choose 2) * (t ^ N * z)⁻¹ ^ N) *
        ∏ m ∈ range N, ((1 + t ^ (m + 1) * z) * (1 + t ^ m * z⁻¹)) := by
  set x := (t ^ N * z)⁻¹ with hx
  rw [two_mul, prod_range_add, prod_mul_distrib]
  have e2 : ∀ j, 1 + t ^ (N + j) * x = 1 + t ^ j * z⁻¹ := fun j => by
    rw [hx, pow_add]; field_simp
  simp_rw [e2]
  rw [← mul_assoc]
  congr 1
  rw [← prod_range_reflect (fun j => 1 + t ^ j * x) N]
  have e1 : ∀ m ∈ range N, 1 + t ^ (N - 1 - m) * x = (t ^ (N - 1 - m) * x) * (1 + t ^ (m + 1) * z) :=
    fun m hm => by
      have hm' : m < N := mem_range.mp hm
      have : t ^ (N - 1 - m) * t ^ (m + 1) = t ^ N := by rw [← pow_add]; congr 1; omega
      have hxz : t ^ N * (x * z) = 1 := by rw [hx]; field_simp
      rw [show (t ^ (N - 1 - m) * x) * (1 + t ^ (m + 1) * z) =
        t ^ (N - 1 - m) * x + (t ^ (N - 1 - m) * t ^ (m + 1)) * (x * z) by ring, this, hxz]
      ring
  rw [prod_congr rfl e1, prod_mul_distrib, prod_range_reflect (fun j => t ^ j * x) N, prod_mul_distrib,
    prod_pow_eq_pow_sum, Finset.sum_range_id, Nat.choose_two_right, prod_const, card_range]

/-- **Finite Jacobi triple product.** -/
theorem finite_triple_product (t z : F) (ht : t ≠ 0) (hz : z ≠ 0) (N : ℕ) :
    ∏ m ∈ range N, ((1 + t ^ (m + 1) * z) * (1 + t ^ m * z⁻¹)) =
      ∑ j ∈ range (2 * N + 1), qbinom t (2 * N) j * (t ^ tri ((N : ℤ) - j) * z ^ ((N : ℤ) - j)) := by
  have hx0 : (t ^ (N.choose 2) * (t ^ N * z)⁻¹ ^ N) ≠ 0 := by simp [ht, hz]
  have h := prod_reflect_split t z ht hz N
  rw [qbinomial_theorem] at h
  have h2 : ∏ m ∈ range N, ((1 + t ^ (m + 1) * z) * (1 + t ^ m * z⁻¹)) =
      (t ^ (N.choose 2) * (t ^ N * z)⁻¹ ^ N)⁻¹ *
        ∑ k ∈ range (2 * N + 1), t ^ (k.choose 2) * qbinom t (2 * N) k * (t ^ N * z)⁻¹ ^ k := by
    rw [h, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  rw [h2, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← term_identity t z ht hz N j]
  ring

end Field


/-! ### Analytic part over a complete ultrametric field -/

section Analytic

/-- Euler's product `C_t = ∏_{m ≥ 1} (1 - t^m)`. -/
noncomputable def euler (t : K) : K := ∏' m : ℕ, (1 - t ^ (m + 1))

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem norm_neg_pow_le (t : K) (m : ℕ) : ‖-t ^ (m + 1)‖ ≤ ‖t‖ ^ (m + 1) := by
  rw [norm_neg, norm_pow]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem eulerPart_eq (t : K) (n : ℕ) :
    eulerPart t n = ∏ m ∈ range n, (1 + -t ^ (m + 1)) := by
  simp [eulerPart, sub_eq_add_neg]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem euler_eq (t : K) : euler t = ∏' m : ℕ, (1 + -t ^ (m + 1)) := by
  simp [euler, sub_eq_add_neg]

omit [CompleteSpace K] in
theorem norm_eulerPart (t : K) (ht : ‖t‖ < 1) (n : ℕ) : ‖eulerPart t n‖ = 1 := by
  rw [eulerPart_eq]
  exact norm_prod_one_add _ fun m _ =>
    (norm_neg_pow_le t m).trans_lt (pow_lt_one₀ (norm_nonneg _) ht (by omega))

theorem norm_euler (t : K) (ht : ‖t‖ < 1) : ‖euler t‖ = 1 := by
  rw [euler_eq]; exact norm_tprod_one_add (norm_nonneg _) ht (norm_neg_pow_le t)

/-- The Euler constant is nonzero (indeed a unit of norm one) for `‖t‖ < 1`. -/
theorem euler_ne_zero (t : K) (ht : ‖t‖ < 1) : euler t ≠ 0 := by
  intro h; have := norm_euler t ht; rw [h, norm_zero] at this; exact zero_ne_one this

theorem norm_euler_sub_eulerPart (t : K) (ht : ‖t‖ < 1) (n : ℕ) :
    ‖euler t - eulerPart t n‖ ≤ ‖t‖ ^ (n + 1) := by
  rw [euler_eq, eulerPart_eq]
  exact norm_tprod_sub_partialProd (norm_nonneg _) ht (norm_neg_pow_le t) n

omit [IsUltrametricDist K] in
theorem tendsto_eulerPart (t : K) (ht : ‖t‖ < 1) :
    Tendsto (eulerPart t) atTop (𝓝 (euler t)) := by
  have := tendsto_partialProd (norm_nonneg _) ht (norm_neg_pow_le t)
  rw [← euler_eq] at this
  exact this.congr fun n => (eulerPart_eq t n).symm

omit [CompleteSpace K] in
theorem norm_qbinom_le (t : K) (ht : ‖t‖ ≤ 1) : ∀ n k, ‖qbinom t n k‖ ≤ 1
  | 0, 0 => by simp [qbinom]
  | 0, _ + 1 => by simp [qbinom]
  | _ + 1, 0 => by simp [qbinom]
  | n + 1, k + 1 => by
    rw [qbinom_succ_succ]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_qbinom_le t ht n k) ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ht) (norm_nonneg _) (norm_qbinom_le t ht n (k + 1))

theorem norm_qbinom_sub_inv_euler (t : K) (ht : ‖t‖ < 1) (n j : ℕ) (hj : j ≤ n) :
    ‖qbinom t n j - (euler t)⁻¹‖ ≤ ‖t‖ ^ (min j (n - j) + 1) := by
  set C := euler t
  have hC : ‖C‖ = 1 := norm_euler t ht
  have hC0 : C ≠ 0 := euler_ne_zero t ht
  have he : ∀ a, ‖eulerPart t a‖ = 1 := norm_eulerPart t ht
  have he0 : ∀ a, eulerPart t a ≠ 0 := fun a h => by have := he a; rw [h, norm_zero] at this; simp at this
  have hd : ∀ a, ‖eulerPart t a - C‖ ≤ ‖t‖ ^ (a + 1) := fun a => by
    rw [norm_sub_rev]; exact norm_euler_sub_eulerPart t ht a
  have hrel := qbinom_mul_eulerPart t n j hj
  have hq : qbinom t n j = eulerPart t n / (eulerPart t j * eulerPart t (n - j)) := by
    rw [← hrel]; field_simp [he0 j, he0 (n - j)]
  have key : qbinom t n j - C⁻¹ = ((eulerPart t n - C) * C - (eulerPart t j - C) * eulerPart t (n - j)
      - C * (eulerPart t (n - j) - C)) / (eulerPart t j * eulerPart t (n - j) * C) := by
    rw [hq]; field_simp [he0 j, he0 (n - j), hC0]; ring
  have hr0 := norm_nonneg t
  have hmono : ∀ a, min j (n - j) ≤ a → ‖t‖ ^ (a + 1) ≤ ‖t‖ ^ (min j (n - j) + 1) :=
    fun a ha => pow_le_pow_of_le_one hr0 ht.le (by omega)
  rw [key, norm_div, norm_mul, norm_mul, he, he, hC, one_mul, one_mul, div_one]
  refine (norm_sub_le_max_ultra _ _).trans (max_le
    ((norm_sub_le_max_ultra _ _).trans (max_le ?_ ?_)) ?_)
  · rw [norm_mul, hC, mul_one]; exact (hd n).trans (hmono n (by omega))
  · rw [norm_mul, he, mul_one]; exact (hd j).trans (hmono j (by omega))
  · rw [norm_mul, hC, one_mul]; exact (hd (n - j)).trans (hmono (n - j) (by omega))

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- Quadratic decay of theta terms: summable norms. -/
theorem summable_norm_theta_terms (t z : K) (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hz : z ≠ 0) :
    Summable (fun n : ℤ => ‖t ^ tri n * z ^ n‖) := by
  set A := ‖t‖ with hA
  set c := ‖z‖ with hc
  have hA0 : 0 < A := norm_pos_iff.mpr ht0
  have hc0 : 0 < c := norm_pos_iff.mpr hz
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (max c c⁻¹) (one_lt_inv₀ hA0 |>.mpr ht)
  have hM1 : c ≤ A⁻¹ ^ M := (le_max_left _ _).trans hM.le
  have hM2 : c⁻¹ ≤ A⁻¹ ^ M := (le_max_right _ _).trans hM.le
  have hg : Summable (fun n : ℤ => A ^ n.natAbs) := by
    refine Summable.of_nat_of_neg ?_ ?_ <;>
      simpa using summable_geometric_of_lt_one hA0.le ht
  refine Summable.of_norm_bounded_eventually hg ?_
  have hfin : {n : ℤ | ¬ (‖‖t ^ tri n * z ^ n‖‖ ≤ A ^ n.natAbs)} ⊆
      (Finset.Icc (-(2 * M + 3 : ℤ)) (2 * M + 3) : Set ℤ) := by
    intro n hn
    simp only [Set.mem_setOf_eq] at hn
    simp only [Finset.coe_Icc, Set.mem_Icc]
    by_contra hcon
    apply hn
    have hk : 2 * M + 3 ≤ n.natAbs := by omega
    rw [norm_norm, norm_mul, norm_zpow, norm_zpow, ← hA, ← hc]
    have htri := tri_mul_two n
    set k := n.natAbs with hkdef
    have hzpow : c ^ n ≤ A⁻¹ ^ (M * k) := by
      rcases Int.natAbs_eq n with h | h
      · rw [h, zpow_natCast, pow_mul]
        exact pow_le_pow_left₀ hc0.le hM1 _
      · rw [h, zpow_neg, zpow_natCast, ← inv_pow, pow_mul]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hc0.le) hM2 _
    have hexp : (k : ℤ) ≤ tri n - (M * k : ℕ) := by
      have hk2 : (n : ℤ) * n = (k : ℤ) * k := by
        rw [hkdef, Int.natCast_natAbs, ← abs_mul_abs_self n]
      have hnk : -(k : ℤ) ≤ n := by rw [hkdef, Int.natCast_natAbs]; exact neg_abs_le n
      have hk' : (2 * M + 3 : ℤ) ≤ k := by exact_mod_cast hk
      push_cast
      nlinarith
    calc A ^ tri n * c ^ n ≤ A ^ tri n * A⁻¹ ^ (M * k) :=
          mul_le_mul_of_nonneg_left hzpow (zpow_nonneg hA0.le _)
      _ = A ^ (tri n - (M * k : ℕ)) := by
          rw [zpow_sub₀ hA0.ne', zpow_natCast, inv_pow, div_eq_mul_inv]
      _ ≤ A ^ (k : ℤ) := zpow_le_zpow_right_of_le_one₀ hA0 ht.le hexp
      _ = A ^ k := zpow_natCast _ _
  exact (Finset.finite_toSet _).subset hfin

/-- The limit lemma: Gaussian-binomial weighted symmetric partial sums. -/
theorem tendsto_qbinom_sum (t : K) (ht : ‖t‖ < 1) (b : ℤ → K)
    (hb : Summable b) :
    Tendsto (fun N : ℕ => ∑ j ∈ range (2 * N + 1), qbinom t (2 * N) j * b ((N : ℤ) - j)) atTop
      (𝓝 ((euler t)⁻¹ * ∑' n, b n)) := by
  set C := euler t
  have hre : ∀ N : ℕ, ∑ j ∈ range (2 * N + 1), qbinom t (2 * N) j * b ((N : ℤ) - j) =
      ∑ j ∈ range (2 * N + 1), (qbinom t (2 * N) j - C⁻¹) * b ((N : ℤ) - j) +
        C⁻¹ * ∑ n ∈ Icc (-(N : ℤ)) N, b n := by
    intro N
    have hidx : ∑ j ∈ range (2 * N + 1), b ((N : ℤ) - j) = ∑ n ∈ Icc (-(N : ℤ)) N, b n := by
      refine Finset.sum_nbij' (fun j => (N : ℤ) - j) (fun n => ((N : ℤ) - n).toNat) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_range, mem_Icc] at *
        omega
      · intro n hn; simp only [mem_range, mem_Icc] at *
        omega
      · intro j _; simp
      · intro n hn; simp only [mem_Icc] at *
        omega
      · intro j _; rfl
    rw [← hidx, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [hre]
  rw [← zero_add (C⁻¹ * ∑' n, b n)]
  refine Tendsto.add ?_ ((hb.hasSum.comp tendsto_Icc_neg).const_mul _)
  rw [NormedAddCommGroup.tendsto_nhds_zero]
  intro ε hε
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  -- tail bound for `b`
  have hfin : {n : ℤ | δ ≤ ‖b n‖}.Finite := by
    have := hb.tendsto_cofinite_zero.norm
    rw [norm_zero] at this
    have h2 := Filter.eventually_cofinite.mp (this.eventually (gt_mem_nhds hδ0))
    simpa [not_lt] using h2
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℕ, ∀ n : ℤ, K0 < n.natAbs → ‖b n‖ < δ := by
    obtain ⟨K0, hK0⟩ := (hfin.image Int.natAbs).bddAbove
    refine ⟨K0, fun n hn => ?_⟩
    by_contra hcon
    exact absurd (hK0 ⟨n, not_lt.mp hcon, rfl⟩) (by omega)
  set B := ∑ n ∈ Icc (-(K0 : ℤ)) K0, ‖b n‖
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ => norm_nonneg _
  have hB : ∀ n : ℤ, n.natAbs ≤ K0 → ‖b n‖ ≤ B := fun n hn =>
    single_le_sum (f := fun n => ‖b n‖) (fun _ _ => norm_nonneg _)
      (by simp only [mem_Icc]; omega)
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (div_pos hδ0 (by linarith : (0 : ℝ) < B + 1)) ht
  filter_upwards [eventually_ge_atTop (K0 + L)] with N hN
  refine lt_of_le_of_lt ?_ (by linarith : δ < ε)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ0.le fun j hj => ?_
  have hj' : j ≤ 2 * N := by simp only [mem_range] at hj; omega
  have hq := norm_qbinom_sub_inv_euler t ht (2 * N) j hj'
  have hq1 : ‖qbinom t (2 * N) j - C⁻¹‖ ≤ 1 :=
    hq.trans (pow_le_one₀ (norm_nonneg _) ht.le)
  rw [norm_mul]
  by_cases hn : ((N : ℤ) - j).natAbs ≤ K0
  · have hmin : L ≤ min j (2 * N - j) + 1 := by
      have k1 : N ≤ j + K0 := by omega
      have k2 : j ≤ N + K0 := by omega
      omega
    have h1 : ‖qbinom t (2 * N) j - C⁻¹‖ ≤ δ / (B + 1) :=
      hq.trans ((pow_le_pow_of_le_one (norm_nonneg _) ht.le hmin).trans hL.le)
    have h2 := hB _ hn
    calc ‖qbinom t (2 * N) j - C⁻¹‖ * ‖b ((N : ℤ) - j)‖ ≤ δ / (B + 1) * B :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ ≤ δ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  · have h2 := (hK0 ((N : ℤ) - j) (by omega)).le
    calc ‖qbinom t (2 * N) j - C⁻¹‖ * ‖b ((N : ℤ) - j)‖ ≤ 1 * δ :=
          mul_le_mul hq1 h2 (norm_nonneg _) zero_le_one
      _ = δ := one_mul _

/-- The paired triple-product factor `(1 + t^(m+1) z)(1 + t^m z⁻¹)`. -/
def tripleFactor (t z : K) (m : ℕ) : K := (1 + t ^ (m + 1) * z) * (1 + t ^ m * z⁻¹)

omit [IsUltrametricDist K] in
theorem multipliable_tripleFactor (t z : K) (ht : ‖t‖ < 1) :
    Multipliable (tripleFactor t z) := by
  have key : tripleFactor t z = fun m =>
      1 + (t ^ (m + 1) * z + t ^ m * z⁻¹ + t ^ (m + 1) * z * (t ^ m * z⁻¹)) := by
    funext m; unfold tripleFactor; ring
  rw [key]
  refine multipliable_one_add_of_summable (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => ?_) ((summable_geometric_of_lt_one (norm_nonneg _) ht).mul_left
      (‖z‖ + ‖z⁻¹‖ + ‖z‖ * ‖z⁻¹‖)))
  have h1 : ‖t‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) ht.le
  have h0 : 0 ≤ ‖t‖ ^ m := pow_nonneg (norm_nonneg _) m
  have hz0 := norm_nonneg z
  have hz1 := norm_nonneg z⁻¹
  refine (norm_add₃_le).trans ?_
  simp only [norm_mul, norm_pow, pow_succ]
  have ht0 := norm_nonneg t
  have a1 : ‖t‖ ^ m * ‖t‖ * ‖z‖ ≤ ‖t‖ ^ m * ‖z‖ := by
    have := mul_le_mul_of_nonneg_left ht.le (mul_nonneg h0 hz0); nlinarith
  have a2 : ‖t‖ ^ m * ‖t‖ * ‖z‖ * (‖t‖ ^ m * ‖z⁻¹‖) ≤ ‖t‖ ^ m * (‖z‖ * ‖z⁻¹‖) := by
    have : ‖t‖ ^ m * ‖t‖ ≤ 1 := mul_le_one₀ h1 ht0 ht.le
    have := mul_le_mul_of_nonneg_right this (mul_nonneg h0 (mul_nonneg hz0 hz1))
    nlinarith
  nlinarith

open GateAKernels.Task1 in
omit [IsUltrametricDist K] [CompleteSpace K] in
theorem theta_eq_tsum_tri (t z : K) : theta t z = ∑' n : ℤ, t ^ tri n * z ^ n := rfl

open GateAKernels.Task1 in
/-- **Jacobi triple product** (pinned normalization), for `0 < ‖t‖ < 1`, `z ≠ 0`:
`θ_t(z) = C_t · ∏_{m ≥ 0} (1 + t^(m+1) z)(1 + t^m z⁻¹)`. -/
theorem jacobi_triple_product (t z : K) (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hz : z ≠ 0) :
    theta t z = euler t * ∏' m, tripleFactor t z m := by
  have hsum : Summable (fun n : ℤ => t ^ tri n * z ^ n) :=
    (summable_norm_theta_terms t z ht0 ht hz).of_norm
  have h1 := tendsto_qbinom_sum t ht _ hsum
  have h2 := (multipliable_tripleFactor t z ht).hasProd.tendsto_prod_nat
  have e : ∀ N : ℕ, ∏ m ∈ range N, tripleFactor t z m =
      ∑ j ∈ range (2 * N + 1), qbinom t (2 * N) j * (t ^ tri ((N : ℤ) - j) * z ^ ((N : ℤ) - j)) :=
    fun N => finite_triple_product t z ht0 hz N
  have h3 := tendsto_nhds_unique (h2.congr e) h1
  rw [h3, theta_eq_tsum_tri, ← mul_assoc, mul_inv_cancel₀ (euler_ne_zero t ht), one_mul]


/-! ### General facts about convergent products used downstream -/

omit [CompleteSpace K] in
theorem hasProd_eq_zero_of_factor {g : ℕ → K} {a : K} (hg : HasProd g a) {i : ℕ} (hi : g i = 0) :
    a = 0 := by
  refine tendsto_nhds_unique hg (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop {i}] with s hs
  exact (prod_eq_zero (singleton_subset_iff.mp hs) hi).symm

omit [CompleteSpace K] in
omit [IsUltrametricDist K] in
theorem norm_tprod_eq_one {g : ℕ → K} (hg : Multipliable g) (h : ∀ m, ‖g m‖ = 1) :
    ‖∏' m, g m‖ = 1 := by
  have h2 := hg.hasProd.norm
  have e : (fun x => ‖g x‖) = fun _ => (1 : ℝ) := funext h
  rw [e] at h2
  exact h2.unique hasProd_one

omit [IsUltrametricDist K] in
theorem multipliable_pair {x y : ℕ → K} {r cx cy : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx : ∀ m, ‖x m‖ ≤ cx * r ^ m) (hy : ∀ m, ‖y m‖ ≤ cy * r ^ m) :
    Multipliable (fun m => (1 + x m) * (1 + y m)) := by
  have key : (fun m => (1 + x m) * (1 + y m)) = fun m => 1 + (x m + y m + x m * y m) := by
    funext m; ring
  rw [key]
  have hcx : 0 ≤ cx := by have := (norm_nonneg _).trans (hx 0); simpa using this
  have hcy : 0 ≤ cy := by have := (norm_nonneg _).trans (hy 0); simpa using this
  refine multipliable_one_add_of_summable (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => ?_) ((summable_geometric_of_lt_one hr0 hr1).mul_left (cx + cy + cx * cy)))
  have h1 : r ^ m ≤ 1 := pow_le_one₀ hr0 hr1.le
  have h0 : 0 ≤ r ^ m := pow_nonneg hr0 m
  refine (norm_add₃_le).trans ?_
  rw [norm_mul]
  have := mul_le_mul (hx m) (hy m) (norm_nonneg _) (by positivity)
  have : cx * r ^ m * (cy * r ^ m) ≤ cx * cy * r ^ m := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hcx hcy) h0); nlinarith
  nlinarith [hx m, hy m]

omit [CompleteSpace K] in
theorem norm_pair_eq_one {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖(1 + x) * (1 + y)‖ = 1 := by
  rw [norm_mul, norm_one_add_of_norm_lt_one hx, norm_one_add_of_norm_lt_one hy, one_mul]

end Analytic

end GateAKernels.ThetaTriple

-- Declaration audits for the local pinned-4.32 port.
#print axioms GateAKernels.ThetaTriple.norm_sub_le_max_ultra
#print axioms GateAKernels.ThetaTriple.norm_one_add_of_norm_lt_one
#print axioms GateAKernels.ThetaTriple.norm_prod_one_add
#print axioms GateAKernels.ThetaTriple.norm_partialProd_sub
#print axioms GateAKernels.ThetaTriple.summable_norm_of_le_geom
#print axioms GateAKernels.ThetaTriple.multipliable_one_add_of_le_geom
#print axioms GateAKernels.ThetaTriple.tendsto_partialProd
#print axioms GateAKernels.ThetaTriple.norm_tprod_sub_partialProd
#print axioms GateAKernels.ThetaTriple.norm_tprod_one_add
#print axioms GateAKernels.ThetaTriple.eulerPart
#print axioms GateAKernels.ThetaTriple.qbinom
#print axioms GateAKernels.ThetaTriple.qbinom_zero_right
#print axioms GateAKernels.ThetaTriple.qbinom_succ_succ
#print axioms GateAKernels.ThetaTriple.qbinom_eq_zero_of_lt
#print axioms GateAKernels.ThetaTriple.qbinom_self
#print axioms GateAKernels.ThetaTriple.eulerPart_succ
#print axioms GateAKernels.ThetaTriple.qbinom_mul_eulerPart
#print axioms GateAKernels.ThetaTriple.qbinomial_theorem
#print axioms GateAKernels.ThetaTriple.tri
#print axioms GateAKernels.ThetaTriple.tri_mul_two
#print axioms GateAKernels.ThetaTriple.choose_two_mul_two
#print axioms GateAKernels.ThetaTriple.tri_sub_eq
#print axioms GateAKernels.ThetaTriple.term_identity
#print axioms GateAKernels.ThetaTriple.prod_reflect_split
#print axioms GateAKernels.ThetaTriple.finite_triple_product
#print axioms GateAKernels.ThetaTriple.euler
#print axioms GateAKernels.ThetaTriple.norm_neg_pow_le
#print axioms GateAKernels.ThetaTriple.eulerPart_eq
#print axioms GateAKernels.ThetaTriple.euler_eq
#print axioms GateAKernels.ThetaTriple.norm_eulerPart
#print axioms GateAKernels.ThetaTriple.norm_euler
#print axioms GateAKernels.ThetaTriple.euler_ne_zero
#print axioms GateAKernels.ThetaTriple.norm_euler_sub_eulerPart
#print axioms GateAKernels.ThetaTriple.tendsto_eulerPart
#print axioms GateAKernels.ThetaTriple.norm_qbinom_le
#print axioms GateAKernels.ThetaTriple.norm_qbinom_sub_inv_euler
#print axioms GateAKernels.ThetaTriple.summable_norm_theta_terms
#print axioms GateAKernels.ThetaTriple.tendsto_qbinom_sum
#print axioms GateAKernels.ThetaTriple.tripleFactor
#print axioms GateAKernels.ThetaTriple.multipliable_tripleFactor
#print axioms GateAKernels.ThetaTriple.theta_eq_tsum_tri
#print axioms GateAKernels.ThetaTriple.jacobi_triple_product
#print axioms GateAKernels.ThetaTriple.hasProd_eq_zero_of_factor
#print axioms GateAKernels.ThetaTriple.norm_tprod_eq_one
#print axioms GateAKernels.ThetaTriple.multipliable_pair
#print axioms GateAKernels.ThetaTriple.norm_pair_eq_one
