import RequestProject.Parshin.CycleGeometry.ActualSourceDivisor
import RequestProject.Parshin.CycleGeometry.DyadicClass
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ArithCoh.Parshin.CycleGeometry.Concrete
open SourceChannelSeventeen

theorem cleared_class_is_negative_shadow :
    Divisors.classMap Divisors.clearedFrobenius= -Dyadic.shadowClass := by
  simpa [Dyadic.shadowClass,Dyadic.pointClass,Divisors.pointClass,map_nsmul] using
    Divisors.cleared_frobenius_class

/-- Unconditional nonvanishing of the concrete displayed divisor class in the
actual localized elliptic coordinate-ring class group. No Ceresa extraction
or cycle-specialization identity is assumed or asserted here. -/
theorem concrete_dyadic_frobenius_nonzero :
    Dyadic.toDyadic (Divisors.classMap Divisors.clearedFrobenius) ≠ 0 := by
  rw [cleared_class_is_negative_shadow,map_neg,neg_ne_zero]
  exact Dyadic.dyadic_shadow_nonzero

theorem concrete_frobenius_nonzero : Divisors.classMap Divisors.clearedFrobenius ≠ 0 := by
  intro h
  apply concrete_dyadic_frobenius_nonzero
  rw [h,map_zero]

theorem concrete_frobenius_order11 :
    addOrderOf (Divisors.classMap Divisors.clearedFrobenius)=11 := by
  rw [cleared_class_is_negative_shadow,addOrderOf_neg]
  unfold Dyadic.shadowClass
  exact (addOrderOf_injective Dyadic.pointClass WeierstrassCurve.Affine.Point.toClass_injective
    ((4:ℕ) • Bridge.S)).trans
    Bridge.actual_four_shadow_order11
end ArithCoh.Parshin.CycleGeometry.Concrete
