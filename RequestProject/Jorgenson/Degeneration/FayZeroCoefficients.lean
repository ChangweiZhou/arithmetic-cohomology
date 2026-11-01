module

public import RequestProject.Jorgenson.Degeneration.FayKernelCorrection

/-! # The actual zero coefficient sequence and Neumann uniqueness -/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Fay

@[simp] theorem coefficientFunction_zero (j : Fin 2) (z : ℂ) :
    coefficientFunction 0 j z = 0 := by simp [coefficientFunction_eq_tsum]

@[simp] theorem angularWeight_zero (j : Fin 2) (τ : ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ) : angularWeight 0 j τ hρ hτ = 0 := by
  apply BoundedContinuousFunction.ext
  intro t
  change angularWeightValue 0 j τ ρ t = 0
  simp only [angularWeightValue, coefficientFunction_zero, mul_zero]

@[simp] theorem weightedIntegral_zero_weight (f : AngularFunctions) :
    weightedIntegralCLM 0 f = 0 := by simp [weightedIntegralCLM_apply]

theorem KernelColumns.fixed_point_zero (K : KernelColumns) (τ : ℂ)
    (hτ : K.admissible τ) (a : CoeffSpace) (ha : a = K.sewingOperator τ a) : a = 0 := by
  have h := K.solution_unique τ hτ 0 a (by simpa only [zero_add] using ha)
  simpa only [KernelColumns.solution, map_zero] using h

open ArithCoh.Jorgenson.Surface Plumbing Differentials

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}

@[simp] theorem FixedKernelData.correction_zero (D : FixedKernelData B S e₁ e₂)
    (τ : ℂ) (hτ : ‖τ‖ < D.radius) : D.correction 0 τ hτ = 0 := by
  apply Subtype.ext
  funext i z
  change 0 + (weightedIntegralCLM (angularWeight 0 0 τ D.radius_pos hτ)
    (coefficient (D.kernel 0) i z) +
    weightedIntegralCLM (angularWeight 0 1 τ D.radius_pos hτ) (coefficient (D.kernel 1) i z)) = 0
  rw [angularWeight_zero, angularWeight_zero, weightedIntegral_zero_weight,
    weightedIntegral_zero_weight, add_zero, add_zero]

end ArithCoh.Jorgenson.Degeneration.Fay
