import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.MWDivisionFrobenius.Diagnostic

/-- Conditional diagnostic at the integral/dyadic coefficient level. The
cycle specialization and cleared scalar relation are explicit hypotheses;
no rationalized finite-field point is declared nonzero. -/
theorem dyadic_coefficient_congruence {G : Type*} [AddCommGroup G]
    (P Q : G) (d M r : ℕ) (a : ℤ)
    (hshadow : (d:ℤ) • Q=(2*(d:ℤ)) • P)
    (hcleared : (2^r:ℤ) • Q=a • P)
    (hmod : M ∣ addOrderOf ((d:ℤ) • P)) : (M:ℤ) ∣ a-2^(r+1) := by
  have hz : (a-2^(r+1):ℤ) • ((d:ℤ) • P)=0 := by
    calc
      _=(d:ℤ) • (a • P)-(2^r:ℤ) • ((2*(d:ℤ)) • P) := by simp only [smul_smul,pow_succ]; module
      _=(d:ℤ) • ((2^r:ℤ) • Q)-(2^r:ℤ) • ((d:ℤ) • Q) := by rw [hcleared,hshadow]
      _=0 := by simp only [smul_smul]; rw [mul_comm,sub_self]
  have horder : (addOrderOf ((d:ℤ) • P):ℤ) ∣ a-2^(r+1) := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz
  have hm : (M:ℤ) ∣ (addOrderOf ((d:ℤ) • P):ℤ) := by exact_mod_cast hmod
  exact hm.trans horder

def moduli : Finset ℕ := {1,3,5,7,9,11,15,17,21,27}
theorem combined_odd_modulus : moduli.lcm id=176715 := by decide +kernel
theorem odd_modulus_factorization : (176715:ℕ)=3^3*5*7*11*17 := by norm_num
theorem combine_congruences (a : ℤ) (h : ∀ M ∈ moduli, (M:ℤ) ∣ a) : (176715:ℤ) ∣ a := by
  have hh : moduli.lcm id ∣ a.natAbs := by
    apply Finset.lcm_dvd_iff.mpr
    intro M hM
    exact Int.natCast_dvd.mp (h M hM)
  rw [combined_odd_modulus] at hh
  exact (Int.natCast_dvd (m:=176715)).mpr hh

/-- Even integral coefficients already give arbitrarily large alternatives
to 2 satisfying all these congruences. Finite congruences do not fix c. -/
theorem unbounded_coefficient_alternatives (N : ℕ) :
    ∃ a : ℤ, (N:ℤ)<a ∧ a ≠ 2 ∧ (176715:ℤ) ∣ a-2 := by
  refine ⟨2+176715*((N:ℤ)+1),?_,?_,?_⟩
  · omega
  · omega
  · exact ⟨(N:ℤ)+1,by ring⟩
end ArithCoh.Parshin.MWDivisionFrobenius.Diagnostic
