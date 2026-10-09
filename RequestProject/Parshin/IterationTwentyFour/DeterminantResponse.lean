import RequestProject.Parshin.IterationTwentyFour.WeightedProjection
import RequestProject.Parshin.IterationTwentyFour.PacketDerivatives

/-! Actual cotree inclusion mass equals the Gram cofactor response for all
lengths in each explicit maximal model. Positivity then identifies inclusion
probability, inverse-Gram diagonal and logarithmic derivative. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
open scoped Matrix BigOperators
namespace ArithCoh.Parshin.IterationTwentyFour

def cofactorResponse (B : Matrix (Fin 3) (Fin 6) ℝ) (l : Fin 6 → ℝ) (e : Fin 6) : ℝ :=
  l e * (Bᵀ * (cycleGram B l).adjugate * B) e e

def inverseResponse (B : Matrix (Fin 3) (Fin 6) ℝ) (l : Fin 6 → ℝ) (e : Fin 6) : ℝ :=
  l e * (Bᵀ * (cycleGram B l)⁻¹ * B) e e

theorem inverseResponse_cofactor (B : Matrix (Fin 3) (Fin 6) ℝ) (l : Fin 6 → ℝ) (e : Fin 6) :
    inverseResponse B l e = cofactorResponse B l e / (cycleGram B l).det := by
  simp only [inverseResponse, cofactorResponse, Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  ring

theorem cycleProjection_diagonal (B : Matrix (Fin 3) (Fin 6) ℝ) {l : Fin 6 → ℝ}
    (hl : ∀ e, 0 ≤ l e) (e : Fin 6) :
    cycleProjection B l e e = inverseResponse B l e := by
  unfold cycleProjection gramProjection
  rw [weightedCycles_gram B hl]
  unfold weightedCycles
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  have h : (Matrix.diagonal (fun e => Real.sqrt (l e)) * Bᵀ * (cycleGram B l)⁻¹) *
      (B * Matrix.diagonal (fun e => Real.sqrt (l e))) =
    Matrix.diagonal (fun e => Real.sqrt (l e)) *
      (Bᵀ * (cycleGram B l)⁻¹ * B) * Matrix.diagonal (fun e => Real.sqrt (l e)) := by
    simp only [Matrix.mul_assoc]
  rw [h, Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold inverseResponse
  have hsq := Real.mul_self_sqrt (hl e)
  calc
    _ = (Real.sqrt (l e)*Real.sqrt (l e)) * (Bᵀ * (cycleGram B l)⁻¹ * B) e e := by ring
    _ = _ := by rw [hsq]

theorem model1_cofactor_response (l : Fin 6 → ℝ) (e : Fin 6) :
    cofactorResponse cycles1 l e = inclusionMass cotrees1 l e := by
  fin_cases e <;>
    simp (disch := decide) [cofactorResponse, cycleGram, cycles1, cotrees1, inclusionMass,
      Matrix.adjugate_fin_three, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_succ, Finset.sum_insert, Finset.prod_insert] <;> ring

theorem model1_weight_projection {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) (e : Fin 6) :
    inclusionWeight cotrees1 l e = cycleProjection cycles1 l e e := by
  rw [cycleProjection_diagonal cycles1 (fun e => (hl e).le),
    inverseResponse_cofactor, model1_cofactor_response, cycleGram1_det]
  rfl

theorem model2_cofactor_response (l : Fin 6 → ℝ) (e : Fin 6) :
    cofactorResponse cycles2 l e = inclusionMass cotrees2 l e := by
  fin_cases e <;>
    simp (disch := decide) [cofactorResponse, cycleGram, cycles2, cotrees2, inclusionMass,
      Matrix.adjugate_fin_three, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_succ, Finset.sum_insert, Finset.prod_insert] <;> ring

theorem model2_weight_projection {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) (e : Fin 6) :
    inclusionWeight cotrees2 l e = cycleProjection cycles2 l e e := by
  rw [cycleProjection_diagonal cycles2 (fun e => (hl e).le),
    inverseResponse_cofactor, model2_cofactor_response, cycleGram2_det]
  rfl

theorem model3_cofactor_response (l : Fin 6 → ℝ) (e : Fin 6) :
    cofactorResponse cycles3 l e = inclusionMass cotrees3 l e := by
  fin_cases e <;>
    simp (disch := decide) [cofactorResponse, cycleGram, cycles3, cotrees3, inclusionMass,
      Matrix.adjugate_fin_three, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_succ, Finset.sum_insert, Finset.prod_insert] <;> ring

theorem model3_weight_projection {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) (e : Fin 6) :
    inclusionWeight cotrees3 l e = cycleProjection cycles3 l e e := by
  rw [cycleProjection_diagonal cycles3 (fun e => (hl e).le),
    inverseResponse_cofactor, model3_cofactor_response, cycleGram3_det]
  rfl

theorem model4_cofactor_response (l : Fin 6 → ℝ) (e : Fin 6) :
    cofactorResponse cycles4 l e = inclusionMass cotrees4 l e := by
  fin_cases e <;>
    simp (disch := decide) [cofactorResponse, cycleGram, cycles4, cotrees4, inclusionMass,
      Matrix.adjugate_fin_three, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_succ, Finset.sum_insert, Finset.prod_insert] <;> ring

theorem model4_weight_projection {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) (e : Fin 6) :
    inclusionWeight cotrees4 l e = cycleProjection cycles4 l e e := by
  rw [cycleProjection_diagonal cycles4 (fun e => (hl e).le),
    inverseResponse_cofactor, model4_cofactor_response, cycleGram4_det]
  rfl

theorem model5_cofactor_response (l : Fin 6 → ℝ) (e : Fin 6) :
    cofactorResponse cycles5 l e = inclusionMass cotrees5 l e := by
  fin_cases e <;>
    simp (disch := decide) [cofactorResponse, cycleGram, cycles5, cotrees5, inclusionMass,
      Matrix.adjugate_fin_three, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_succ, Finset.sum_insert, Finset.prod_insert] <;> ring

theorem model5_weight_projection {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) (e : Fin 6) :
    inclusionWeight cotrees5 l e = cycleProjection cycles5 l e e := by
  rw [cycleProjection_diagonal cycles5 (fun e => (hl e).le),
    inverseResponse_cofactor, model5_cofactor_response, cycleGram5_det]
  rfl

theorem model1_log_gram_derivative {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) (e : Fin 6) :
    HasDerivAt (fun x => Real.log (cycleGram cycles1 (Function.update l e x)).det)
      (cycleProjection cycles1 l e e / l e) (l e) := by
  have h := log_packet_edge_hasDerivAt cotrees1_nonempty hl e
  rw [model1_weight_projection hl e] at h
  simpa only [cycleGram1_det] using h

theorem model2_log_gram_derivative {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) (e : Fin 6) :
    HasDerivAt (fun x => Real.log (cycleGram cycles2 (Function.update l e x)).det)
      (cycleProjection cycles2 l e e / l e) (l e) := by
  have h := log_packet_edge_hasDerivAt cotrees2_nonempty hl e
  rw [model2_weight_projection hl e] at h
  simpa only [cycleGram2_det] using h

theorem model3_log_gram_derivative {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) (e : Fin 6) :
    HasDerivAt (fun x => Real.log (cycleGram cycles3 (Function.update l e x)).det)
      (cycleProjection cycles3 l e e / l e) (l e) := by
  have h := log_packet_edge_hasDerivAt cotrees3_nonempty hl e
  rw [model3_weight_projection hl e] at h
  simpa only [cycleGram3_det] using h

theorem model4_log_gram_derivative {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) (e : Fin 6) :
    HasDerivAt (fun x => Real.log (cycleGram cycles4 (Function.update l e x)).det)
      (cycleProjection cycles4 l e e / l e) (l e) := by
  have h := log_packet_edge_hasDerivAt cotrees4_nonempty hl e
  rw [model4_weight_projection hl e] at h
  simpa only [cycleGram4_det] using h

theorem model5_log_gram_derivative {l : Fin 6 → ℝ} (hl : ∀ e, 0<l e) (e : Fin 6) :
    HasDerivAt (fun x => Real.log (cycleGram cycles5 (Function.update l e x)).det)
      (cycleProjection cycles5 l e e / l e) (l e) := by
  have h := log_packet_edge_hasDerivAt cotrees5_nonempty hl e
  rw [model5_weight_projection hl e] at h
  simpa only [cycleGram5_det] using h

end ArithCoh.Parshin.IterationTwentyFour
