import RequestProject.Parshin.DyadicHodgeCompactness.CompactBounds
import Mathlib.NumberTheory.Padics.ProperSpace

set_option autoImplicit false
namespace ArithCoh.Parshin.DyadicHodgeCompactness

instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩

/-- All integral dyadic parameters avoid both discriminants, including the
central fibres. This is a unit statement over Z₂, not good reduction. -/
theorem dyadic_disk_discriminant_unit (a : PadicInt 2) (n : ℕ) :
    IsUnit (1-4*a^n) := by
  have h4 : ‖(4 : PadicInt 2)‖ < 1 := by
    simpa using (PadicInt.norm_int_lt_one_iff_dvd (p := 2) 4).mpr (by norm_num)
  have hx : ‖(4 : PadicInt 2)*a^n‖ < 1 := by
    simpa [mul_comm] using PadicInt.norm_lt_one_mul (z1 := a^n) h4
  apply PadicInt.isUnit_iff.mpr
  have hne : ‖(1 : PadicInt 2)‖ ≠ ‖-(4*a^n)‖ := by simpa using ne_of_gt hx
  rw [sub_eq_add_neg, PadicInt.norm_add_eq_max_of_ne hne]
  simp only [norm_one, norm_neg]
  exact max_eq_left (le_of_lt hx)

/-- The compact finite parameter disk is the actual p-adic integer space. -/
theorem z2_continuous_order_bound (f : PadicInt 2 → ℝ) (hf : Continuous f) :
    ∃ M : ℕ, ∀ a, |f a| ≤ 3*(M : ℝ)*Real.log 2 := by
  obtain ⟨M, hM⟩ := compact_log_order_bound Set.univ isCompact_univ f hf.continuousOn
  exact ⟨M, fun a => hM a (Set.mem_univ a)⟩

end ArithCoh.Parshin.DyadicHodgeCompactness
