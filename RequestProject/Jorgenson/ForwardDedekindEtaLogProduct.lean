module

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Tactic.Ring

/-! Actual Mathlib Dedekind eta logarithmic product at a genuine upper-half-plane period. Absolute summability and
nonvanishing are produced from the existing q-product, so no logarithmic
identity or product normalization is assumed. -/

@[expose] public noncomputable section

open Function
open scoped UpperHalfPlane BigOperators

namespace ArithCoh.Jorgenson.ForwardKronecker

theorem eta_log_norm_terms_summable (z : ℍ) :
    Summable (fun n : ℕ => Real.log ‖1 - ModularForm.eta_q n z‖) := by
  simpa only [sub_eq_add_neg] using
    (ModularForm.summable_eta_q z).summable_log_norm_one_add

theorem eta_norm_eq_exp_log_product (z : ℍ) :
    ‖ModularForm.eta z‖ = Real.exp
      (-Real.pi * z.im / 12 + ∑' n : ℕ, Real.log ‖1 - ModularForm.eta_q n z‖) := by
  have hm : Multipliable (fun n : ℕ => 1 - ModularForm.eta_q n z) := by
    simpa only [sub_eq_add_neg] using
      multipliable_one_add_of_summable (ModularForm.summable_eta_q z)
  have hp (n : ℕ) : 0 < ‖1 - ModularForm.eta_q n z‖ :=
    norm_pos_iff.mpr (ModularForm.one_sub_eta_q_ne_zero n z.2)
  rw [ModularForm.eta, norm_mul, hm.norm_tprod,
    ← Real.rexp_tsum_eq_tprod hp (eta_log_norm_terms_summable z),
    Periodic.norm_qParam, ← Real.exp_add]
  congr 1
  rw [UpperHalfPlane.coe_im]
  ring

theorem eta_log_norm_eq_log_product (z : ℍ) :
    Real.log ‖ModularForm.eta z‖ =
      -Real.pi * z.im / 12 + ∑' n : ℕ, Real.log ‖1 - ModularForm.eta_q n z‖ := by
  rw [eta_norm_eq_exp_log_product, Real.log_exp]

end ArithCoh.Jorgenson.ForwardKronecker
