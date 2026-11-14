module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Deligne §11.2: the algebraic reduction on the whole Picard group

This reduction requires no factorization through degree and no selected degree-indexed
family. Its application to the paper still requires constructing the actual canonical
map defect as an additive function on the actual Picard group and proving Serre
compatibility for every line bundle. These analytic/geometric inputs are not produced here.
-/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.DelignePicard

/-- Serre symmetry kills the entire Picard summand, including degree-zero classes. -/
theorem rank_only {P : Type*} [AddCommGroup P] (ω : P) (Φ : P × ℤ →+ ℝ)
    (serre : ∀ L : P, Φ (L, 1) = Φ (ω - L, 1)) :
    ∀ (L : P) (r : ℤ), Φ (L, r) = Φ (0, 1) * r := by
  have split (L : P) (r : ℤ) : Φ (L, r) = Φ (L, 0) + Φ (0, r) := by
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using Φ.map_add (L, 0) (0, r)
  have hw : Φ (ω, 0) = 0 := by
    have hs := serre 0
    rw [split 0 1, split (ω - 0) 1] at hs
    have hz : Φ (0, 0) = 0 := Φ.map_zero
    simpa [hz] using hs.symm
  have hL (L : P) : Φ (L, 0) = 0 := by
    have hs := serre L
    rw [split L 1, split (ω - L) 1] at hs
    have ha := Φ.map_add (L, 0) (ω - L, 0)
    simp only [Prod.mk_add_mk, add_sub_cancel, add_zero] at ha
    rw [hw] at ha
    linarith
  intro L r
  rw [split, hL, zero_add]
  have hr := Φ.map_zsmul (0, 1) r
  simpa only [Prod.smul_mk, smul_zero, zsmul_eq_mul, mul_one, Int.cast_one,
    mul_comm] using hr

end ArithCoh.Jorgenson.Degeneration.DelignePicard
