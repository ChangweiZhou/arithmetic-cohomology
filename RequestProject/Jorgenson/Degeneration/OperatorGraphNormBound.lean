module
public import RequestProject.Jorgenson.Degeneration.ClosedOperatorTestGraph
public import Mathlib.Analysis.SpecialFunctions.Sqrt
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration
variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

theorem originalGraph_norm_bound (u : E × E) (v : F × F) (c : ℝ) (hc : 0 ≤ c)
    (h₁ : ‖u.1‖^2 = c * ‖v.1‖^2) (h₂ : ‖u.2‖^2 = c * ‖v.2‖^2) :
    ‖u‖ ≤ Real.sqrt c * ‖v‖ := by
  rw [Prod.norm_def]
  apply max_le
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).mp
    rw [mul_pow,Real.sq_sqrt hc,h₁]
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_fst_le v)) hc
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).mp
    rw [mul_pow,Real.sq_sqrt hc,h₂]
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_snd_le v)) hc
end ArithCoh.Jorgenson.Degeneration
