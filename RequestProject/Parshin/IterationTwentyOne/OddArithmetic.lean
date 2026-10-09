import RequestProject.Parshin.IterationTwentyOne.CianiAlgebra
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.ZMod.Basic

/-! Universal odd-prime separation and fixed raw 2-adic valuation. The plane
candidate is not silently equated with the actual stable boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ArithCoh.Parshin.IterationTwentyOne

/-- The four bad residue factors cannot collide when 2 and 3 are units. -/
theorem bad_factors_disjoint {K : Type*} [Field K] (h2 : (2:K)≠0)
    (h3 : (3:K)≠0) (n : K) :
    ¬(n-2=0 ∧ n-1=0) ∧ ¬(n-2=0 ∧ 3*n-2=0) ∧
    ¬(n-2=0 ∧ n+2=0) ∧ ¬(n-1=0 ∧ 3*n-2=0) ∧
    ¬(n-1=0 ∧ n+2=0) ∧ ¬(3*n-2=0 ∧ n+2=0) := by
  have h4 : (4:K)≠0 := by convert mul_ne_zero h2 h2 using 1 <;> norm_num
  have h8 : (8:K)≠0 := by convert mul_ne_zero h2 h4 using 1 <;> norm_num
  repeat' constructor
  · rintro ⟨ha,hb⟩;have : (1:K)=0 := by linear_combination hb-ha
    exact one_ne_zero this
  · rintro ⟨ha,hb⟩;have : (4:K)=0 := by linear_combination hb-3*ha
    exact h4 this
  · rintro ⟨ha,hb⟩;have : (4:K)=0 := by linear_combination hb-ha
    exact h4 this
  · rintro ⟨ha,hb⟩;have : (1:K)=0 := by linear_combination hb-3*ha
    exact one_ne_zero this
  · rintro ⟨ha,hb⟩;have : (3:K)=0 := by linear_combination hb-ha
    exact h3 this
  · rintro ⟨ha,hb⟩;have : (8:K)=0 := by linear_combination 3*hb-ha
    exact h8 this

/-- At a denominator prime all four bad factors are units. -/
theorem denominator_bad_factor_avoidance {K : Type*} [Field K]
    (h2 : (2:K)≠0) {N : K} (hN : N=0) :
    N^2-2≠0 ∧ N^2-1≠0 ∧ 3*N^2-2≠0 ∧ N^2+2≠0 := by
  subst N
  simpa using And.intro (neg_ne_zero.mpr h2)
    (And.intro (neg_ne_zero.mpr (one_ne_zero : (1:K)≠0))
      (And.intro (neg_ne_zero.mpr h2) h2))

def progression (k : ℤ) : ℤ := 24*k+3
def oddQuotient (k : ℤ) : ℤ := 72*k^2+18*k+1

theorem progression_square_minus_one (k : ℤ) :
    progression k^2-1=8*oddQuotient k := by unfold progression oddQuotient;ring

theorem odd_quotient (k : ℤ) : ¬(2:ℤ)∣oddQuotient k := by
  rw [Int.dvd_iff_emod_eq_zero]
  norm_num [oddQuotient,Int.add_emod,Int.mul_emod]

/-- All raw nonconstant factors after removing the known 8 are odd. -/
theorem odd_residual_product (k : ℤ) : ¬(2:ℤ)∣
    ((progression k^2-2)^6*oddQuotient k*(3*progression k^2-2)^4*(progression k^2+2)^2) := by
  rw [Int.dvd_iff_emod_eq_zero]
  norm_num [progression,oddQuotient,Int.add_emod,Int.sub_emod,Int.mul_emod,pow_succ]

theorem candidate_two_factorization (k : ℤ) :
    planeDiscriminantCandidate (progression k^2)=2^31*
      ((progression k^2-2)^6*oddQuotient k*(3*progression k^2-2)^4*(progression k^2+2)^2) := by
  unfold planeDiscriminantCandidate
  rw [progression_square_minus_one]
  ring

/-- Uniform genuine integer valuation, not three numerical examples. -/
theorem candidate_two_valuation (k : ℤ) :
    padicValInt 2 (planeDiscriminantCandidate (progression k^2))=31 := by
  let b := (progression k^2-2)^6*oddQuotient k*(3*progression k^2-2)^4*(progression k^2+2)^2
  have hb : ¬(2:ℤ)∣b := odd_residual_product k
  have hb0 : b≠0 := by intro h;exact hb (h ▸ dvd_zero _)
  rw [candidate_two_factorization,padicValInt.mul (by norm_num) hb0,
    padicValInt.eq_zero_of_not_dvd hb]
  rw [add_zero]
  have he : (2:ℤ)^31=(((2:ℕ)^31:ℕ):ℤ) := by norm_cast
  rw [he,padicValInt.of_nat,padicValNat.prime_pow]

/-- A comparison formula with nonnegative defects bounds every 2-adic term.
Actual stable-discriminant/Horikawa comparison remains an explicit input. -/
theorem bounded_two_adic_comparison {delta j i : ℝ}
    (hd : 0 ≤ delta) (hj : 0 ≤ j) (hi : 0 ≤ i) (hcomparison : 31 = delta + 9*j + i) :
    delta≤31 ∧ j≤31/9 ∧ i≤31 := by constructor;linarith;constructor <;> linarith

end ArithCoh.Parshin.IterationTwentyOne
