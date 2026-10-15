import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Tower
variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

def normalizedDiscriminant (F : Type*) [Field F] [NumberField F] : ℝ :=
  Real.log ((NumberField.discr F).natAbs:ℝ)/(Module.finrank ℚ F:ℝ)

def relativeNorm : ℕ := Ideal.absNorm (differentIdeal (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L))

theorem actual_discriminant_tower :
    (NumberField.discr L).natAbs=relativeNorm K L*(NumberField.discr K).natAbs^Module.finrank K L :=
  NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (NumberField.RingOfIntegers K) L (NumberField.RingOfIntegers L)

theorem relativeNorm_pos : 0<relativeNorm K L := by
  have hL : (NumberField.discr L).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero L)
  have ht := actual_discriminant_tower K L
  by_contra hz
  have hh : relativeNorm K L=0 := by omega
  rw [hh,zero_mul] at ht
  exact hL ht

theorem normalized_tower :
    normalizedDiscriminant L=normalizedDiscriminant K+
      Real.log (relativeNorm K L:ℝ)/(Module.finrank ℚ L:ℝ) := by
  have hn : (0:ℝ)<(relativeNorm K L:ℝ) := by exact_mod_cast relativeNorm_pos K L
  have hK : (0:ℝ)<((NumberField.discr K).natAbs:ℝ) := by
    exact_mod_cast (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  have ht := actual_discriminant_tower K L
  have hlog := congrArg (fun n : ℕ => Real.log (n:ℝ)) ht
  dsimp only at hlog
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul hn.ne' (pow_ne_zero _ hK.ne'),Real.log_pow] at hlog
  have hr : (Module.finrank ℚ K:ℝ)*(Module.finrank K L:ℝ)=(Module.finrank ℚ L:ℝ) := by
    exact_mod_cast Module.finrank_mul_finrank ℚ K L
  have hdegK : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
  have hdegL : (Module.finrank ℚ L:ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=L)).ne'
  unfold normalizedDiscriminant
  apply (div_eq_iff hdegL).mpr
  field_simp
  linear_combination (Module.finrank ℚ K:ℝ)*hlog+(Real.log ((NumberField.discr K).natAbs:ℝ))*hr

theorem normalized_discriminant_monotone : normalizedDiscriminant K ≤ normalizedDiscriminant L := by
  rw [normalized_tower K L]
  have hn : (1:ℝ) ≤ (relativeNorm K L:ℝ) := by exact_mod_cast relativeNorm_pos K L
  have hlog : 0 ≤ Real.log (relativeNorm K L:ℝ) := Real.log_nonneg hn
  have hdeg : (0:ℝ) ≤ (Module.finrank ℚ L:ℝ) := by positivity
  exact le_add_of_nonneg_right (div_nonneg hlog hdeg)
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Tower
