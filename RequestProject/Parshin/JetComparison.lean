module
public import RequestProject.Parshin.Multipoint
public import Mathlib.Data.Nat.Factorial.Basic

/-! # Appendix: the normalized jet constant

The standard disk Taylor-coefficient/Bessel bound and Hadamard give individual
row log bounds. We prove their sum, retaining the exact sqrt(g!) constant.
-/
set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin

theorem sum_log_factorial (g : ℕ) :
    (∑ j ∈ Finset.range g, Real.log ((j+1:ℕ):ℝ)) = Real.log (g.factorial:ℝ) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast Nat.succ_ne_zero g)
        (by exact_mod_cast Nat.factorial_ne_zero g)]
    ring

theorem sum_jet_weights (g : ℕ) :
    (∑ j ∈ Finset.range g, ((j+1:ℕ):ℝ)) = (g:ℝ)*(g+1)/2 := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem jet_comparison {g : ℕ} {row : ℕ → ℝ} {logRatio logDet : ℝ}
    (hrow : ∀ j < g, row j ≤ ((j+1:ℕ):ℝ)*logRatio
      +1/2*Real.log ((j+1:ℕ):ℝ)-1/2*Real.log Real.pi)
    (hHadamard : logDet ≤ ∑ j ∈ Finset.range g, row j) :
    logDet ≤ (g:ℝ)*(g+1)/2*logRatio+1/2*Real.log (g.factorial:ℝ)
      -(g:ℝ)/2*Real.log Real.pi := by
  have hs := Finset.sum_le_sum (fun j hj => hrow j (Finset.mem_range.mp hj))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum] at hs
  rw [sum_jet_weights, sum_log_factorial] at hs
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  nlinarith
end ArithCoh.Parshin
