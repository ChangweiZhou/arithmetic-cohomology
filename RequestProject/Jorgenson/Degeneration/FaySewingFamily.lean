module

public import RequestProject.Jorgenson.Degeneration.FaySewingInverse
public import RequestProject.Jorgenson.Degeneration.FayCauchyCoefficients

/-! # The coefficient sewing family and its first-order convergence

The actual infinite equation is solved for all sufficiently small complex
parameters, with explicit O(|τ|) norm error. The totalized family is the
fixed seed outside the proved smallness region; all sewing assertions are
restricted to that region, which contains every parameter tending to zero
eventually. No global geometric differential or period matrix is asserted.
-/

@[expose] public noncomputable section

open Set Topology Filter

namespace ArithCoh.Jorgenson.Degeneration.Fay

/-- Actual Neumann solution on the smallness region, and the seed elsewhere. -/
def KernelColumns.solvedCoefficients (K : KernelColumns) (a₀ : CoeffSpace) (τ : ℂ) : CoeffSpace := by
  classical
  exact if hτ : K.admissible τ then K.solution τ hτ a₀ else a₀

theorem KernelColumns.solvedCoefficients_error (K : KernelColumns) (a₀ : CoeffSpace) (τ : ℂ) :
    ‖K.solvedCoefficients a₀ τ - a₀‖ ≤ 8 * K.C * ‖τ‖ * ‖a₀‖ := by
  classical
  by_cases hτ : K.admissible τ
  · simpa only [KernelColumns.solvedCoefficients, dif_pos hτ] using K.solution_error τ hτ a₀
  · simp only [KernelColumns.solvedCoefficients, dif_neg hτ, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) K.nonneg_C) (norm_nonneg τ)) (norm_nonneg a₀)

theorem KernelColumns.solvedCoefficients_equation (K : KernelColumns) (a₀ : CoeffSpace) (τ : ℂ)
    (hτ : K.admissible τ) :
    K.solvedCoefficients a₀ τ = a₀ + K.sewingOperator τ (K.solvedCoefficients a₀ τ) := by
  classical
  simp only [KernelColumns.solvedCoefficients, dif_pos hτ]
  exact K.solution_equation τ hτ a₀

/-- The family solves the actual infinite coefficient matching equation. -/
theorem KernelColumns.solvedCoefficients_coordinate_equation (K : KernelColumns) (a₀ : CoeffSpace) (τ : ℂ)
    (hτ : K.admissible τ) (i : CoeffIndex) :
    K.solvedCoefficients a₀ τ i = a₀ i + ∑' n, τ ^ (n + 1) *
      (K.solvedCoefficients a₀ τ (0, n) * K.value 0 n i +
        K.solvedCoefficients a₀ τ (1, n) * K.value 1 n i) := by
  have h := congrArg (fun a : CoeffSpace => a i) (K.solvedCoefficients_equation a₀ τ hτ)
  change K.solvedCoefficients a₀ τ i = a₀ i + K.sewingOperator τ (K.solvedCoefficients a₀ τ) i at h
  rw [K.sewingOperator_apply τ (by linarith [hτ.1])] at h
  exact h

/-- Norm convergence of the actual sewn coefficient family with an
explicit first-order bound, for every complex parameter tending to zero. -/
theorem KernelColumns.solvedCoefficients_tendsto (K : KernelColumns) (a₀ : CoeffSpace)
    {α : Type*} {F : Filter α} (τ : α → ℂ) (hτ : Tendsto τ F (𝓝 0)) :
    Tendsto (fun a => K.solvedCoefficients a₀ (τ a)) F (𝓝 a₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hn : Tendsto (fun a => ‖τ a‖) F (𝓝 (0 : ℝ)) := by simpa using hτ.norm
  have hb : Tendsto (fun a => 8 * K.C * ‖τ a‖ * ‖a₀‖) F (𝓝 (0 : ℝ)) := by
    simpa using (hn.const_mul (8 * K.C)).mul_const ‖a₀‖
  exact squeeze_zero (fun a => norm_nonneg _) (fun a => K.solvedCoefficients_error a₀ (τ a)) hb

theorem KernelColumns.eventually_solved (K : KernelColumns) (a₀ : CoeffSpace)
    {α : Type*} {F : Filter α} (τ : α → ℂ) (hτ : Tendsto τ F (𝓝 0)) :
    ∀ᶠ a in F, K.solvedCoefficients a₀ (τ a) = a₀ +
      K.sewingOperator (τ a) (K.solvedCoefficients a₀ (τ a)) := by
  filter_upwards [K.eventually_admissible τ hτ] with a ha
  exact K.solvedCoefficients_equation a₀ (τ a) ha

end ArithCoh.Jorgenson.Degeneration.Fay
