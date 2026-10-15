import RequestProject.Parshin.AbsoluteBudgetCorestriction.MainExpressionLog
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.PrimeFin
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Support

def cuspPrimes (delta : ℕ) : Finset ℕ := delta.primeFactors.filter
  (fun p => 5 ≤ p ∧ padicValNat p delta % 3 ≠ 0)
def contactPrimes (B delta : ℕ) : Finset ℕ := B.primeFactors.filter
  (fun p => 5 ≤ p ∧ delta % p ≠ 0 ∧ padicValNat p B % 2=1)
def C3 (delta : ℕ) : ℝ := ∑ p ∈ cuspPrimes delta, Real.log (p:ℝ)
def O2 (B delta : ℕ) : ℝ := ∑ p ∈ contactPrimes B delta, Real.log (p:ℝ)

theorem exact_padic_order (p e cof n : ℕ) (hp : Nat.Prime p)
    (hfac : n=p^e*cof) (hcof : cof % p ≠ 0) : padicValNat p n=e := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hc : cof ≠ 0 := by intro hz; simp [hz] at hcof
  have hnd : ¬ p ∣ cof := fun hh => hcof (Nat.mod_eq_zero_of_dvd hh)
  rw [hfac,padicValNat.mul (pow_ne_zero _ hp.ne_zero) hc,padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hnd,add_zero]

theorem cusp_certificate_member (p e cof n : ℕ) (hp : Nat.Prime p)
    (h5 : 5 ≤ p) (he : e % 3 ≠ 0) (hfac : n=p^e*cof) (hcof : cof % p ≠ 0) :
    p ∈ cuspPrimes n := by
  have hc : cof ≠ 0 := by intro hz; simp [hz] at hcof
  have hn : n ≠ 0 := by rw [hfac]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hc
  have hpos : e ≠ 0 := by intro hz; simp [hz] at he
  have hdiv : p ∣ n := by rw [hfac]; exact dvd_mul_of_dvd_left (dvd_pow_self p hpos) cof
  unfold cuspPrimes
  refine Finset.mem_filter.mpr ⟨hp.mem_primeFactors hdiv hn,h5,?_⟩
  rw [exact_padic_order p e cof n hp hfac hcof]
  exact he

theorem contact_certificate_member (p e cof B delta : ℕ) (hp : Nat.Prime p)
    (h5 : 5 ≤ p) (he : e % 2=1) (hfac : B=p^e*cof) (hcof : cof % p ≠ 0)
    (hdelta : delta % p ≠ 0) : p ∈ contactPrimes B delta := by
  have hc : cof ≠ 0 := by intro hz; simp [hz] at hcof
  have hB : B ≠ 0 := by rw [hfac]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hc
  have hpos : e ≠ 0 := by omega
  have hdiv : p ∣ B := by rw [hfac]; exact dvd_mul_of_dvd_left (dvd_pow_self p hpos) cof
  unfold contactPrimes
  refine Finset.mem_filter.mpr ⟨hp.mem_primeFactors hdiv hB,h5,hdelta,?_⟩
  rw [exact_padic_order p e cof B hp hfac hcof]
  exact he

theorem log_product (s : Finset ℕ) (hpos : ∀ p ∈ s, 0<p) :
    Real.log (((∏ p ∈ s, p):ℕ):ℝ)=∑ p ∈ s, Real.log (p:ℝ) := by
  rw [Nat.cast_prod,Real.log_prod]
  intro p hp
  exact_mod_cast (hpos p hp).ne'

theorem certified_cusp_log (s : Finset ℕ) (delta : ℕ) (hsubset : s ⊆ cuspPrimes delta) :
    Real.log (((∏ p ∈ s, p):ℕ):ℝ) ≤ C3 delta := by
  have h5 : ∀ p ∈ cuspPrimes delta, 5 ≤ p := fun p hp => by unfold cuspPrimes at hp; exact (Finset.mem_filter.mp hp).2.1
  rw [log_product s (fun p hp => by have := h5 p (hsubset hp); omega)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun p hp _ => Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by have := h5 p hp; omega)))

theorem certified_contact_log (s : Finset ℕ) (B delta : ℕ) (hsubset : s ⊆ contactPrimes B delta) :
    Real.log (((∏ p ∈ s, p):ℕ):ℝ) ≤ O2 B delta := by
  have h5 : ∀ p ∈ contactPrimes B delta, 5 ≤ p := fun p hp => by unfold contactPrimes at hp; exact (Finset.mem_filter.mp hp).2.1
  rw [log_product s (fun p hp => by have := h5 p (hsubset hp); omega)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun p hp _ => Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by have := h5 p hp; omega)))
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Support
