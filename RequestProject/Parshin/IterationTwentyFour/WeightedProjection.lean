import RequestProject.Parshin.IterationTwentyFour.MaximalModels
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Concrete positive graph lengths produce the projection: the inverse-Gram
premise is discharged by the actual five determinant identities. -/
set_option autoImplicit false
noncomputable section
open scoped Matrix BigOperators
namespace ArithCoh.Parshin.IterationTwentyFour

def weightedCycles (B : Matrix (Fin 3) (Fin 6) ℝ) (l : Fin 6 → ℝ) :=
  B * Matrix.diagonal (fun e => Real.sqrt (l e))

theorem weightedCycles_gram (B : Matrix (Fin 3) (Fin 6) ℝ) {l : Fin 6 → ℝ}
    (hl : ∀ e, 0 ≤ l e) :
    weightedCycles B l * (weightedCycles B l)ᵀ = cycleGram B l := by
  unfold weightedCycles cycleGram
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hd : Matrix.diagonal (fun e => Real.sqrt (l e)) *
      Matrix.diagonal (fun e => Real.sqrt (l e)) = Matrix.diagonal l := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext e
    exact Real.mul_self_sqrt (hl e)
  calc
    (B * Matrix.diagonal (fun e => Real.sqrt (l e))) *
        (Matrix.diagonal (fun e => Real.sqrt (l e)) * Bᵀ) =
      B * (Matrix.diagonal (fun e => Real.sqrt (l e)) *
        Matrix.diagonal (fun e => Real.sqrt (l e))) * Bᵀ := by
          simp only [Matrix.mul_assoc]
    _ = B * Matrix.diagonal l * Bᵀ := by rw [hd]

def cycleProjection (B : Matrix (Fin 3) (Fin 6) ℝ) (l : Fin 6 → ℝ) :=
  gramProjection (weightedCycles B l)

theorem cycleProjection_package (B : Matrix (Fin 3) (Fin 6) ℝ) {l : Fin 6 → ℝ}
    (hl : ∀ e, 0 < l e) (hd : 0 < (cycleGram B l).det) :
    (∀ e, 0 ≤ cycleProjection B l e e ∧ cycleProjection B l e e ≤ 1) ∧
    (∑ e, cycleProjection B l e e) = 3 ∧
    (∀ e, ∑ f, response (cycleProjection B l) e f = 0) ∧
    (∀ z : Fin 6 → ℝ, 0 ≤ ∑ e, ∑ f, z e * response (cycleProjection B l) e f * z f) := by
  have h : IsUnit (weightedCycles B l * (weightedCycles B l)ᵀ).det := by
    rw [weightedCycles_gram B (fun e => (hl e).le)]
    exact isUnit_iff_ne_zero.mpr hd.ne'
  have hs := gramProjection_symmetric (weightedCycles B l)
  have hi := gramProjection_idempotent (weightedCycles B l) h
  refine ⟨fun e => projection_diagonal_bounds hs hi e, ?_,
    fun e => response_row_sum hs hi e, fun z => response_energy_nonneg hs hi z⟩
  have ht := gramProjection_trace (weightedCycles B l) h
  simpa [Matrix.trace, cycleProjection] using ht

theorem model1_projection_package {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) :
    (∀ e, 0 ≤ cycleProjection cycles1 l e e ∧ cycleProjection cycles1 l e e ≤ 1) ∧
    (∑ e, cycleProjection cycles1 l e e) = 3 ∧
    (∀ e, ∑ f, response (cycleProjection cycles1 l) e f = 0) ∧
    (∀ z : Fin 6 → ℝ, 0 ≤ ∑ e, ∑ f, z e * response (cycleProjection cycles1 l) e f * z f) :=
  cycleProjection_package cycles1 hl (cycleGram1_positive hl)

theorem model2_projection_package {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) :
    (∀ e, 0 ≤ cycleProjection cycles2 l e e ∧ cycleProjection cycles2 l e e ≤ 1) ∧
    (∑ e, cycleProjection cycles2 l e e) = 3 ∧
    (∀ e, ∑ f, response (cycleProjection cycles2 l) e f = 0) ∧
    (∀ z : Fin 6 → ℝ, 0 ≤ ∑ e, ∑ f, z e * response (cycleProjection cycles2 l) e f * z f) :=
  cycleProjection_package cycles2 hl (cycleGram2_positive hl)

theorem model3_projection_package {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) :
    (∀ e, 0 ≤ cycleProjection cycles3 l e e ∧ cycleProjection cycles3 l e e ≤ 1) ∧
    (∑ e, cycleProjection cycles3 l e e) = 3 ∧
    (∀ e, ∑ f, response (cycleProjection cycles3 l) e f = 0) ∧
    (∀ z : Fin 6 → ℝ, 0 ≤ ∑ e, ∑ f, z e * response (cycleProjection cycles3 l) e f * z f) :=
  cycleProjection_package cycles3 hl (cycleGram3_positive hl)

theorem model4_projection_package {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) :
    (∀ e, 0 ≤ cycleProjection cycles4 l e e ∧ cycleProjection cycles4 l e e ≤ 1) ∧
    (∑ e, cycleProjection cycles4 l e e) = 3 ∧
    (∀ e, ∑ f, response (cycleProjection cycles4 l) e f = 0) ∧
    (∀ z : Fin 6 → ℝ, 0 ≤ ∑ e, ∑ f, z e * response (cycleProjection cycles4 l) e f * z f) :=
  cycleProjection_package cycles4 hl (cycleGram4_positive hl)

theorem model5_projection_package {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) :
    (∀ e, 0 ≤ cycleProjection cycles5 l e e ∧ cycleProjection cycles5 l e e ≤ 1) ∧
    (∑ e, cycleProjection cycles5 l e e) = 3 ∧
    (∀ e, ∑ f, response (cycleProjection cycles5 l) e f = 0) ∧
    (∀ z : Fin 6 → ℝ, 0 ≤ ∑ e, ∑ f, z e * response (cycleProjection cycles5 l) e f * z f) :=
  cycleProjection_package cycles5 hl (cycleGram5_positive hl)

end ArithCoh.Parshin.IterationTwentyFour
