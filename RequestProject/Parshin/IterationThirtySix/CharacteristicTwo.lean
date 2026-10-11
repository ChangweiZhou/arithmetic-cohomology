import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic

/-! The actual rank-two exchange block in characteristic two is nontrivial
and has square-zero difference from the identity. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.IterationThirtySix
variable {k : Type*} [Field k] [CharP k 2]

def exchangeBlock : (k × k) →ₗ[k] (k × k) :=
  (LinearEquiv.prodComm k k k).toLinearMap

omit [CharP k 2] in
theorem exchangeBlock_involution : exchangeBlock.comp exchangeBlock =
    (LinearMap.id : (k × k) →ₗ[k] (k × k)) := by
  apply LinearMap.ext
  intro x
  rfl

omit [CharP k 2] in
theorem exchangeBlock_ne_id : exchangeBlock ≠
    (LinearMap.id : (k × k) →ₗ[k] (k × k)) := by
  intro h
  have hx := congrArg (fun f : (k × k) →ₗ[k] (k × k) => (f (1, 0)).1) h
  exact zero_ne_one hx

theorem exchangeBlock_difference_square_zero :
    (exchangeBlock (k := k) - LinearMap.id).comp (exchangeBlock - LinearMap.id) =
      (0 : (k × k) →ₗ[k] (k × k)) := by
  apply LinearMap.ext
  intro x
  change (x.1 - x.2 - (x.2 - x.1), x.2 - x.1 - (x.1 - x.2)) = (0, 0)
  ext
  · calc
      _ = (x.1 + x.1) - (x.2 + x.2) := by abel
      _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, sub_self]
  · calc
      _ = (x.2 + x.2) - (x.1 + x.1) := by abel
      _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, sub_self]

omit [CharP k 2] in
theorem exchangeBlock_difference_ne_zero :
    exchangeBlock - (LinearMap.id : (k × k) →ₗ[k] (k × k)) ≠ 0 := by
  exact sub_ne_zero.mpr exchangeBlock_ne_id

end ArithCoh.Parshin.IterationThirtySix
