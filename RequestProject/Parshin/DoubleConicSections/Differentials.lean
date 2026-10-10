import RequestProject.Parshin.DoubleConicSections.Charts
import Mathlib.RingTheory.Kaehler.Basic

noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.DoubleConicSections
variable {R : Type*} [CommRing R] (a : R)
variable {M : Type*} [AddCommGroup M] [Module (Chart R a) M] [Module R M] [IsScalarTower R (Chart R a) M]
variable (D : Derivation R (Chart R a) M)
/-- Relations in the actual module of differentials, valid for every derivation. -/
lemma derivation_y_relation :
    (2 * chartY a) • D (chartY a) =
      D (chartZ a) - algebraMap R (Chart R a) a • D (chartU a) := by
  have h := congrArg D (chart_y_relation a)
  simpa only [D.leibniz_pow, D.leibniz, map_sub, D.map_algebraMap,
    smul_zero, zero_add, add_zero, pow_one, Nat.reduceSub, Nat.cast_smul_eq_nsmul, ofNat_smul_eq_nsmul,
    mul_smul] using h
lemma derivation_u_relation :
    (2 * chartU a) • D (chartU a) = (4 * chartZ a ^ 3) • D (chartZ a) := by
  have h := congrArg D (chart_u_relation a)
  simpa only [D.leibniz_pow, map_add, D.map_one_eq_zero, zero_add,
    pow_one, Nat.reduceSub, Nat.cast_smul_eq_nsmul, ofNat_smul_eq_nsmul, mul_smul] using h
lemma derivation_eliminated_relation :
    (2 * chartU a - 4 * algebraMap R (Chart R a) a * chartZ a ^ 3) •
        D (chartU a) = (8 * chartY a * chartZ a ^ 3) • D (chartY a) := by
  have hy := derivation_y_relation a D
  have hu := derivation_u_relation a D
  have hz : D (chartZ a) = (2 * chartY a) • D (chartY a) +
      algebraMap R (Chart R a) a • D (chartU a) := by
    exact (eq_sub_iff_add_eq.mp hy).symm
  rw [hz, smul_add, smul_smul, smul_smul] at hu
  rw [sub_smul]
  rw [hu]
  module
end ArithCoh.Parshin.DoubleConicSections
