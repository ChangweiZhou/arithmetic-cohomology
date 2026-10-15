import RequestProject.Parshin.IntrinsicDescent.UnitSupport
import RequestProject.Parshin.IntrinsicDescent.CoefficientSupport
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.ModularPacketPowerStress.Supports
open ArithCoh.Parshin.AbsoluteBudgetCorestriction
open ArithCoh.Parshin.IntrinsicDescent
def fixed : Finset ℕ := {2,3,5,7,13,17,23,97,457}
def oddCusp (delta : ℕ) : Finset ℕ := delta.primeFactors.filter
  (fun p => p ∉ fixed ∧ padicValNat p delta % 2=1)
def oddDenominator (v : ℕ) : Finset ℕ := v.primeFactors.filter
  (fun p => p ∉ fixed ∧ padicValNat p v % 2=1)
def Aodd (delta : ℕ) : ℝ := ∑ p ∈ oddCusp delta,
  (Nat.gcd 3 (padicValNat p delta):ℝ)*Real.log (p:ℝ)
def Vodd (v : ℕ) : ℝ := ∑ p ∈ oddDenominator v, Real.log (p:ℝ)

theorem even_power_order (p s n : ℕ) (hp : Nat.Prime p) (hs : s ≠ 0) :
    padicValNat p (s^(2*n)) % 2=0 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  rw [padicValNat.pow _ hs]
  simp [Nat.mul_mod]

/-- Global elimination of denominator parity, including all unknown primes. -/
theorem even_power_no_odd_denominator (s n : ℕ) (hs : s ≠ 0) :
    oddDenominator (s^(2*n))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hh := (Finset.mem_filter.mp hp).2.2
  rw [even_power_order p s n (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1 hs] at hh
  contradiction
theorem even_power_Vodd (s n : ℕ) (hs : s ≠ 0) : Vodd (s^(2*n))=0 := by
  simp [Vodd,even_power_no_odd_denominator s n hs]

theorem odd_cusp_member (p e cof delta : ℕ) (hp : Nat.Prime p)
    (he : e % 2=1) (hfixed : p ∉ fixed)
    (hfac : delta=p^e*cof) (hcof : cof % p ≠ 0) : p ∈ oddCusp delta := by
  have hc : cof ≠ 0 := by intro h; simp [h] at hcof
  have hd : delta ≠ 0 := by rw [hfac]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hc
  have he0 : e ≠ 0 := by omega
  have hdiv : p ∣ delta := by rw [hfac]; exact dvd_mul_of_dvd_left (dvd_pow_self p he0) _
  refine Finset.mem_filter.mpr ⟨hp.mem_primeFactors hdiv hd,hfixed,?_⟩
  rw [Support.exact_padic_order p e cof delta hp hfac hcof]
  exact he

theorem odd_cusp_unit_contact_disjoint (B u v delta : ℕ) :
    Disjoint (oddCusp delta) (UnitSupport.primes B u v delta) := by
  apply Finset.disjoint_left.mpr
  intro p hp hc
  have hdiv : p ∣ delta := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
  have hunit := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2.2.1
  exact hunit (Nat.mod_eq_zero_of_dvd hdiv)

theorem denominator_unit_contact_disjoint (B u v delta : ℕ) :
    Disjoint (oddDenominator v) (UnitSupport.primes B u v delta) := by
  apply Finset.disjoint_left.mpr
  intro p hp hc
  have hdiv : p ∣ v := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
  exact (Finset.mem_filter.mp hc).2.2 (Nat.mod_eq_zero_of_dvd hdiv)

theorem cusp_denominator_disjoint (delta v : ℕ) (hcop : Nat.Coprime delta v) :
    Disjoint (oddCusp delta) (oddDenominator v) := by
  apply Finset.disjoint_left.mpr
  intro p hp hv
  have hp' := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
  have hv' := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hv).1
  have h := Nat.dvd_gcd hp'.2.1 hv'.2.1
  rw [hcop] at h
  exact hp'.1.not_dvd_one h

theorem odd_cusp_partial_log (s : Finset ℕ) (delta : ℕ) (hs : s ⊆ oddCusp delta) :
    Real.log (((∏ p ∈ s, p^(Nat.gcd 3 (padicValNat p delta))):ℕ):ℝ) ≤ Aodd delta := by
  have hp : ∀ p ∈ oddCusp delta, Nat.Prime p := fun p hp =>
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
  have heq : Real.log (((∏ p ∈ s, p^(Nat.gcd 3 (padicValNat p delta))):ℕ):ℝ)=
      ∑ p ∈ s, (Nat.gcd 3 (padicValNat p delta):ℝ)*Real.log (p:ℝ) := by
    rw [Nat.cast_prod,Real.log_prod]
    · apply Finset.sum_congr rfl
      intro p hps
      rw [Nat.cast_pow,Real.log_pow]
    · intro p hps
      exact_mod_cast pow_ne_zero _ (hp p (hs hps)).ne_zero
  rw [heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun p hps _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (hp p hps).one_le)))
end ArithCoh.Parshin.ModularPacketPowerStress.Supports
