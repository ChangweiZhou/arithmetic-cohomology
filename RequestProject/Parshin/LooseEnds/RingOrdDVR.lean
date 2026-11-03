import Mathlib.RingTheory.OrderOfVanishing
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# `Ring.ord` on a discrete valuation ring is the normalized valuation

Several modules (`PicardCanonicalPetri.LocalCokernel`,
`IterationTwentyEight.PetriCokernel`, `PicardDirectDeligneSection`) compute
Petri cokernels as `Ring.ord R s = length (R ⧸ (s))` and leave the
identification with the DVR valuation as a separate statement.  This file
supplies it unconditionally.
-/

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.LooseEnds

open IsDiscreteValuationRing

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem ord_unit (u : Rˣ) : Ring.ord R (u : R) = 0 := by
  have : Ideal.span {(u : R)} = ⊤ := Ideal.span_singleton_eq_top.mpr u.isUnit
  unfold Ring.ord
  rw [this]
  exact Module.length_eq_zero

theorem ord_irreducible {ϖ : R} (hϖ : Irreducible ϖ) : Ring.ord R ϖ = 1 := by
  have hm : Ideal.span {ϖ} = IsLocalRing.maximalIdeal R :=
    ((irreducible_iff_uniformizer ϖ).mp hϖ).symm
  haveI : IsSimpleModule R (R ⧸ Ideal.span {ϖ}) := by
    rw [hm, isSimpleModule_iff_isCoatom]
    exact (IsLocalRing.maximalIdeal.isMaximal R).out
  exact Module.length_eq_one _ _

/-- The quotient length of a nonzero element equals its normalized additive
valuation. -/
theorem ord_eq_addVal {x : R} (hx : x ≠ 0) : Ring.ord R x = (addVal R x : ℕ∞) := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hϖ
  have hnz : ∀ k : ℕ, ϖ ^ k ∈ nonZeroDivisors R := fun k =>
    mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hϖ.ne_zero)
  have hpow : ∀ k : ℕ, Ring.ord R (ϖ ^ k) = k := by
    intro k
    induction k with
    | zero => simp [Ring.ord_one]
    | succ k ih =>
      rw [pow_succ, Ring.ord_mul R (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero), ih,
        ord_irreducible R hϖ]
      push_cast; rfl
  rw [Ring.ord_mul R (hnz n), ord_unit, hpow, zero_add, addVal_def' u hϖ n]

/-- Finiteness: the quotient by a nonzero element has finite length. -/
theorem ord_ne_top {x : R} (hx : x ≠ 0) : Ring.ord R x ≠ ⊤ := by
  rw [ord_eq_addVal R hx]; exact fun h => hx ((addVal_eq_top_iff).mp h)

/-- Additivity in the form used for Petri determinants. -/
theorem ord_mul_eq_add {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    Ring.ord R (x * y) = Ring.ord R x + Ring.ord R y := by
  rw [ord_eq_addVal R (mul_ne_zero hx hy), ord_eq_addVal R hx, ord_eq_addVal R hy,
    addVal_mul]

/-- A uniformizer power has quotient length exactly its exponent. -/
theorem ord_uniformizer_pow {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) :
    Ring.ord R (ϖ ^ n) = n := by
  rw [ord_eq_addVal R (pow_ne_zero _ hϖ.ne_zero), addVal_pow, addVal_uniformizer hϖ]
  simp

end ArithCoh.Parshin.LooseEnds
