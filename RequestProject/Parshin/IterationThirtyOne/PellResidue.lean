import RequestProject.Parshin.IterationThirtyOne.PellFamily
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
namespace ArithCoh.Parshin.IterationThirtyOne

theorem pellPair_mod72_period (n : ℕ) :
    ((pellPair (n+12)).1:ZMod 72)=((pellPair n).1:ZMod 72) ∧
    ((pellPair (n+12)).2:ZMod 72)=((pellPair n).2:ZMod 72) := by
  induction n with
  | zero => norm_num [pellPair] <;> decide
  | succ n ih =>
    rw [show n+1+12=(n+12)+1 by omega]
    change ((3*(pellPair (n+12)).1+2*(pellPair (n+12)).2:ℕ):ZMod 72) =
      ((3*(pellPair n).1+2*(pellPair n).2:ℕ):ZMod 72) ∧
      ((4*(pellPair (n+12)).1+3*(pellPair (n+12)).2:ℕ):ZMod 72) =
      ((4*(pellPair n).1+3*(pellPair n).2:ℕ):ZMod 72)
    push_cast
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem pellPair_fixed_residue (n : ℕ) :
    ((pellPair (12*n+1)).1:ZMod 72)=5 := by
  induction n with
  | zero => norm_num [pellPair] <;> decide
  | succ n ih =>
    rw [show 12*(n+1)+1=(12*n+1)+12 by omega,
      (pellPair_mod72_period (12*n+1)).1]
    exact ih

theorem pellPair_fixed_residue_infinite :
    Set.Infinite (Set.range (fun n => (pellPair (12*n+1)).1)) := by
  apply Set.infinite_range_of_injective
  apply (pellPair_strict.comp ?_).injective
  intro a b h
  change 12*a+1 < 12*b+1
  omega

end ArithCoh.Parshin.IterationThirtyOne
