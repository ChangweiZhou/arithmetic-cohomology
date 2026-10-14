import RequestProject.Parshin.MWDivisionFrobenius.CoefficientDiagnostic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.MWDivisionFrobenius.Diagnostic

/-- The correct dyadic variant allows BOTH geometric identities to hold
only after multiplication by powers of two. Those factors cancel modulo
the odd section-order component. No rationalization is used. -/
theorem coefficient_after_two_primary_errors {G : Type*} [AddCommGroup G]
    (P Q : G) (d M r s t : ℕ) (a : ℤ)
    (hshadow : (2^s:ℤ) • ((d:ℤ) • Q)=(2^s:ℤ) • ((2*(d:ℤ)) • P))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P))
    (hmod : M ∣ addOrderOf ((d:ℤ) • P)) (hodd : Nat.Coprime M 2) :
    (M:ℤ) ∣ a-2^(r+1) := by
  have hz : ((2^(s+t):ℤ)*(a-2^(r+1))) • ((d:ℤ) • P)=0 := by
    calc
      _=(2^s:ℤ) • ((d:ℤ) • ((2^t:ℤ) • (a • P)))-
          (2^t:ℤ) • ((2^r:ℤ) • ((2^s:ℤ) • ((2*(d:ℤ)) • P))) := by
        simp only [smul_smul,pow_add,pow_succ]
        module
      _=(2^s:ℤ) • ((d:ℤ) • ((2^t:ℤ) • ((2^r:ℤ) • Q)))-
          (2^t:ℤ) • ((2^r:ℤ) • ((2^s:ℤ) • ((d:ℤ) • Q))) := by rw [← hcleared,← hshadow]
      _=0 := by simp only [smul_smul]; module
  have horder : (addOrderOf ((d:ℤ) • P):ℤ) ∣ (2^(s+t):ℤ)*(a-2^(r+1)) :=
    addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz
  have hm : (M:ℤ) ∣ (addOrderOf ((d:ℤ) • P):ℤ) := by exact_mod_cast hmod
  have hc : IsCoprime (M:ℤ) ((2:ℤ)^(s+t)) := by
    exact_mod_cast (hodd.pow_right (s+t)).cast (R:=ℤ)
  exact hc.dvd_of_dvd_mul_left (hm.trans horder)
end ArithCoh.Parshin.MWDivisionFrobenius.Diagnostic
