module

public import RequestProject.Jorgenson.Degeneration.FayCoefficientOperator
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # Constructive inverse of the actual coefficient sewing operator

The norm bound is derived from the fixed columns. The Neumann inverse then
constructs a unique solution to a = a₀ + T_τ a, with an explicit O(|τ|)
error. The fixed-kernel geometric realization remains a separate input;
no Fay differential or period asymptotic is assumed in these statements.
-/

@[expose] public noncomputable section

open Set Topology Filter

namespace ArithCoh.Jorgenson.Degeneration.Fay

/-- Explicit smallness conditions on the parameter and fixed kernel bounds. -/
def KernelColumns.admissible (K : KernelColumns) (τ : ℂ) : Prop :=
  K.R * ‖τ‖ ≤ (1 / 2 : ℝ) ∧ 8 * K.C * ‖τ‖ ≤ 1

theorem KernelColumns.operator_norm_linear (K : KernelColumns) (τ : ℂ) (hτ : K.admissible τ) :
    ‖K.sewingOperator τ‖ ≤ 4 * K.C * ‖τ‖ := by
  have hq : K.R * ‖τ‖ < 1 := by linarith [hτ.1]
  apply (K.sewingOperator_norm τ hq).trans
  apply (div_le_iff₀ (by linarith : 0 < 1 - K.R * ‖τ‖)).mpr
  have h := mul_le_mul_of_nonneg_left
    (show (1 / 2 : ℝ) ≤ 1 - K.R * ‖τ‖ by linarith [hτ.1])
    (show 0 ≤ 4 * K.C * ‖τ‖ from mul_nonneg (mul_nonneg (by norm_num) K.nonneg_C) (norm_nonneg τ))
  nlinarith

theorem KernelColumns.operator_norm_half (K : KernelColumns) (τ : ℂ) (hτ : K.admissible τ) :
    ‖K.sewingOperator τ‖ ≤ (1 / 2 : ℝ) := by
  have h := K.operator_norm_linear τ hτ
  linarith [hτ.2]

/-- The actual Neumann-series inverse applied to the fixed seed coefficients. -/
def KernelColumns.solution (K : KernelColumns) (τ : ℂ) (hτ : K.admissible τ) (a₀ : CoeffSpace) : CoeffSpace :=
  (↑((Units.oneSub (K.sewingOperator τ)
    (lt_of_le_of_lt (K.operator_norm_half τ hτ) (by norm_num)))⁻¹) : CoeffOperator) a₀

theorem KernelColumns.solution_equation (K : KernelColumns) (τ : ℂ) (hτ : K.admissible τ) (a₀ : CoeffSpace) :
    K.solution τ hτ a₀ = a₀ + K.sewingOperator τ (K.solution τ hτ a₀) := by
  let u := Units.oneSub (K.sewingOperator τ)
    (lt_of_le_of_lt (K.operator_norm_half τ hτ) (by norm_num))
  have h : (1 - K.sewingOperator τ) * (↑(u⁻¹) : CoeffOperator) = 1 := u.val_inv
  have he := congrArg (fun L : CoeffOperator => L a₀) h
  change K.solution τ hτ a₀ - K.sewingOperator τ (K.solution τ hτ a₀) = a₀ at he
  exact sub_eq_iff_eq_add.mp he

theorem KernelColumns.solution_unique (K : KernelColumns) (τ : ℂ) (hτ : K.admissible τ)
    (a₀ b : CoeffSpace) (hb : b = a₀ + K.sewingOperator τ b) : b = K.solution τ hτ a₀ := by
  let s := K.solution τ hτ a₀
  have hs : s = a₀ + K.sewingOperator τ s := K.solution_equation τ hτ a₀
  have hd : b - s = K.sewingOperator τ (b - s) := by
    calc
      b - s = (a₀ + K.sewingOperator τ b) - (a₀ + K.sewingOperator τ s) := by rw [← hb, ← hs]
      _ = K.sewingOperator τ b - K.sewingOperator τ s := by abel
      _ = K.sewingOperator τ (b - s) := (map_sub _ _ _).symm
  have hn := (K.sewingOperator τ).le_opNorm (b - s)
  rw [← hd] at hn
  have hm := mul_le_mul_of_nonneg_right (K.operator_norm_half τ hτ) (norm_nonneg (b - s))
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (b - s)]

theorem KernelColumns.solution_norm (K : KernelColumns) (τ : ℂ) (hτ : K.admissible τ) (a₀ : CoeffSpace) :
    ‖K.solution τ hτ a₀‖ ≤ 2 * ‖a₀‖ := by
  let s := K.solution τ hτ a₀
  have hs := K.solution_equation τ hτ a₀
  have ht : ‖s‖ ≤ ‖a₀‖ + ‖K.sewingOperator τ s‖ := by
    calc
      ‖s‖ = ‖a₀ + K.sewingOperator τ s‖ := congrArg norm hs
      _ ≤ _ := norm_add_le _ _
  have hn := (K.sewingOperator τ).le_opNorm s
  have hm := mul_le_mul_of_nonneg_right (K.operator_norm_half τ hτ) (norm_nonneg s)
  nlinarith

/-- Quantitative first-order sewing error, derived from the actual inverse. -/
theorem KernelColumns.solution_error (K : KernelColumns) (τ : ℂ) (hτ : K.admissible τ) (a₀ : CoeffSpace) :
    ‖K.solution τ hτ a₀ - a₀‖ ≤ 8 * K.C * ‖τ‖ * ‖a₀‖ := by
  rw [K.solution_equation τ hτ a₀, add_sub_cancel_left]
  calc
    ‖K.sewingOperator τ (K.solution τ hτ a₀)‖ ≤
        ‖K.sewingOperator τ‖ * ‖K.solution τ hτ a₀‖ := (K.sewingOperator τ).le_opNorm _
    _ ≤ (4 * K.C * ‖τ‖) * (2 * ‖a₀‖) := mul_le_mul (K.operator_norm_linear τ hτ)
      (K.solution_norm τ hτ a₀) (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) K.nonneg_C) (norm_nonneg τ))
    _ = _ := by ring

/-- Smallness holds eventually for every complex parameter tending to zero. -/
theorem KernelColumns.eventually_admissible (K : KernelColumns) {α : Type*} {F : Filter α}
    (τ : α → ℂ) (hτ : Tendsto τ F (𝓝 0)) : ∀ᶠ a in F, K.admissible (τ a) := by
  have hn : Tendsto (fun a => ‖τ a‖) F (𝓝 (0 : ℝ)) := by simpa using hτ.norm
  have hR : Tendsto (fun a => K.R * ‖τ a‖) F (𝓝 (0 : ℝ)) := by simpa using hn.const_mul K.R
  have hC : Tendsto (fun a => 8 * K.C * ‖τ a‖) F (𝓝 (0 : ℝ)) := by simpa using hn.const_mul (8 * K.C)
  filter_upwards [(hR.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))),
    (hC.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))] with a h1 h2
  exact ⟨h1.le, h2.le⟩

end ArithCoh.Jorgenson.Degeneration.Fay
