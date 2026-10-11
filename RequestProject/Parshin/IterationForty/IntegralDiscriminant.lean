import RequestProject.Parshin.IterationForty.QuarticAlgebra
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Genuine integer discriminant arithmetic and its prime-factor logarithm.
The equality with the stable boundary remains a geometric input. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationForty

def integralDelta (t : ℤ) : ℤ := 256 * t ^ 3 - 27

theorem integral_discriminant (t : ℤ) : (quartic 0 1 t).discr = integralDelta t :=
  pencil_discriminant t

theorem discriminant_odd (t : ℤ) : ¬(2 : ℤ) ∣ integralDelta t := by
  rintro ⟨k,hk⟩
  unfold integralDelta at hk
  omega

theorem discriminant_nonzero (t : ℤ) : integralDelta t ≠ 0 := by
  intro h
  exact discriminant_odd t (by rw [h]; exact dvd_zero _)

theorem discriminant_three_unit {t : ℤ} (ht : ¬(3 : ℤ) ∣ t) :
    ¬(3 : ℤ) ∣ integralDelta t := by
  have ht3 : (t : ZMod 3) ≠ 0 := by
    intro hz
    exact ht ((ZMod.intCast_zmod_eq_zero_iff_dvd t 3).mp hz)
  intro hd
  have hz : (integralDelta t : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have he : (integralDelta t : ZMod 3) = (t : ZMod 3) ^ 3 := by
    have h256 : (256:ZMod 3)=1 := by decide
    have h27 : (27:ZMod 3)=0 := by decide
    simp only [integralDelta,Int.cast_sub,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat,h256,h27,one_mul,sub_zero]
  rw [he] at hz
  exact pow_ne_zero 3 ht3 hz

theorem exceptional_prime_valuations {t : ℤ} (ht : ¬(3 : ℤ) ∣ t) :
    padicValInt 2 (integralDelta t) = 0 ∧ padicValInt 3 (integralDelta t) = 0 := by
  exact ⟨padicValInt.eq_zero_of_not_dvd (discriminant_odd t),
    padicValInt.eq_zero_of_not_dvd (discriminant_three_unit ht)⟩

theorem discriminant_prime_ge_five {t : ℤ} (ht : ¬(3 : ℤ) ∣ t)
    {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ integralDelta t) : 5 ≤ p := by
  have h2 : p ≠ 2 := by intro h; subst p; exact discriminant_odd t hd
  have h3 : p ≠ 3 := by intro h; subst p; exact discriminant_three_unit ht hd
  have h4 : p ≠ 4 := by intro h; subst p; norm_num at hp
  have hl := hp.two_le
  omega

/-- Exact factorization/log identity; both the support and valuations are actual
arithmetic objects, not an assumed list of bad places. -/
theorem log_nat_factorization {N : ℕ} (hN : N ≠ 0) :
    Real.log (N : ℝ) = ∑ p ∈ N.factorization.support,
      (N.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprime {p : ℕ} (hp : p ∈ N.factorization.support) : p.Prime :=
    (Nat.mem_primeFactors.mp (by simpa using hp)).1
  have hprod : (∏ p ∈ N.factorization.support, (p : ℝ) ^ N.factorization p) = (N : ℝ) := by
    have hn := Nat.factorization_prod_pow_eq_self hN
    unfold Finsupp.prod at hn
    exact_mod_cast hn
  rw [← hprod, Real.log_prod (fun p hp => pow_ne_zero _ (by
    exact_mod_cast (hprime hp).ne_zero))]
  simp only [Real.log_pow]

/-- Every prime in the actual discriminant factorization is tame for 3∤t. -/
theorem discriminant_factorization_support {t : ℤ} (ht : ¬(3 : ℤ) ∣ t)
    {p : ℕ} (hp : p ∈ (integralDelta t).natAbs.factorization.support) :
    p.Prime ∧ 5 ≤ p := by
  have hm : p.Prime ∧ p∣(integralDelta t).natAbs ∧ (integralDelta t).natAbs≠0 := by
    simpa using hp
  have hd : (p : ℤ) ∣ integralDelta t := Int.natCast_dvd.mpr hm.2.1
  exact ⟨hm.1, discriminant_prime_ge_five ht hm.1 hd⟩

/-- The finite prime sum equals log|Delta|/6. Identifying this arithmetic sum
with the stable node thickness requires the tame stable-model producer. -/
theorem discriminant_valuation_log_sum (t : ℤ) :
    (1 / 6 : ℝ) * ∑ p ∈ (integralDelta t).natAbs.factorization.support,
      (padicValInt p (integralDelta t) : ℝ) * Real.log (p : ℝ) =
      (1 / 6 : ℝ) * Real.log ((integralDelta t).natAbs : ℝ) := by
  rw [log_nat_factorization (by simpa using discriminant_nonzero t)]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hm : p.Prime ∧ p∣(integralDelta t).natAbs ∧ (integralDelta t).natAbs≠0 := by
    simpa using hp
  have hprime := hm.1
  rw [Nat.factorization_def _ hprime]
  rfl

end ArithCoh.Parshin.IterationForty
