module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! New reconstruction, 2026-10-09; requires fresh Lean validation.
Construct the literal bounded coordinate multiplier on an arbitrary complex
Hilbert sequence space. No countable indexing assumption is needed. -/

@[expose] public noncomputable section

open scoped ENNReal

namespace ArithCoh.Archimedean

variable {ι : Type*}

theorem l2_norm_sq_summable (f : ℓ²(ι, ℂ)) : Summable (fun i => ‖f i‖ ^ 2) := by
  simpa using (lp.memℓp f).summable (by norm_num : 0 < (2 : ENNReal).toReal)

theorem l2_norm_sq_eq_tsum (f : ℓ²(ι, ℂ)) : ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) f

variable (m : ι → ℂ) {M : ℝ}

theorem l2_diagonal_coefficient_bound (hm : ∀ i, ‖m i‖ ≤ M) (f : ℓ²(ι, ℂ)) (i : ι) :
    ‖m i * f i‖ ^ 2 ≤ M ^ 2 * ‖f i‖ ^ 2 := by
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2) (sq_nonneg _)

def l2DiagonalValue (hm : ∀ i, ‖m i‖ ≤ M) (f : ℓ²(ι, ℂ)) : ℓ²(ι, ℂ) :=
  ⟨fun i => m i * f i, by
    apply memℓp_gen
    have hs : Summable (fun i => ‖m i * f i‖ ^ 2) :=
      ((l2_norm_sq_summable f).mul_left (M ^ 2)).of_nonneg_of_le
        (fun i => sq_nonneg _) (l2_diagonal_coefficient_bound m hm f)
    simpa using hs⟩

@[simp] theorem l2DiagonalValue_apply (hm : ∀ i, ‖m i‖ ≤ M) (f : ℓ²(ι, ℂ)) (i : ι) :
    l2DiagonalValue m hm f i = m i * f i := rfl

theorem l2DiagonalValue_norm_le (hM : 0 ≤ M) (hm : ∀ i, ‖m i‖ ≤ M) (f : ℓ²(ι, ℂ)) :
    ‖l2DiagonalValue m hm f‖ ≤ M * ‖f‖ := by
  have hs : ‖l2DiagonalValue m hm f‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
    rw [l2_norm_sq_eq_tsum, mul_pow, l2_norm_sq_eq_tsum]
    calc
      _ ≤ ∑' i, M ^ 2 * ‖f i‖ ^ 2 :=
        Summable.tsum_le_tsum (l2_diagonal_coefficient_bound m hm f)
          (l2_norm_sq_summable (l2DiagonalValue m hm f))
          ((l2_norm_sq_summable f).mul_left (M ^ 2))
      _ = _ := tsum_mul_left
  nlinarith [norm_nonneg (l2DiagonalValue m hm f), mul_nonneg hM (norm_nonneg f)]

def l2DiagonalOperator (hM : 0 ≤ M) (hm : ∀ i, ‖m i‖ ≤ M) : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) :=
  ({ toFun := l2DiagonalValue m hm
     map_add' := fun f g => by
       apply lp.ext
       funext i
       change m i * (f i + g i) = m i * f i + m i * g i
       ring
     map_smul' := fun c f => by
       apply lp.ext
       funext i
       change m i * (c * f i) = c * (m i * f i)
       ring } : ℓ²(ι, ℂ) →ₗ[ℂ] ℓ²(ι, ℂ)).mkContinuous M (l2DiagonalValue_norm_le m hM hm)

@[simp] theorem l2DiagonalOperator_apply (hM : 0 ≤ M) (hm : ∀ i, ‖m i‖ ≤ M)
    (f : ℓ²(ι, ℂ)) (i : ι) :
    l2DiagonalOperator m hM hm f i = m i * f i := rfl

theorem l2DiagonalOperator_norm_le (hM : 0 ≤ M) (hm : ∀ i, ‖m i‖ ≤ M) :
    ‖l2DiagonalOperator m hM hm‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM (l2DiagonalValue_norm_le m hM hm)

end ArithCoh.Archimedean
