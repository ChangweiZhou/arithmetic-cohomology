import RequestProject.Jorgenson.ForwardFiniteThetaPolarization

open Filter ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators Topology Matrix

#check finiteSchurPeriodBlock_det
#check finitePeriod_det_tendsto
#check finitePolarization_log_identity
#check finiteTheta_one_node_log_polarization
#print axioms finiteSchurPeriodBlock_det
#print axioms finitePeriod_det_tendsto
#print axioms finitePolarization_log_identity
#print axioms finiteTheta_one_node_log_polarization

/-- The determinant computation includes zero transverse genus. -/
example (A : Matrix (Fin 0) (Fin 0) ℝ) (d : Fin 0 → ℝ) (κ : ℝ) :
    (finiteSchurPeriodBlock 0 A d κ).det = κ := by
  rw [finiteSchurPeriodBlock_det, Matrix.det_isEmpty, one_mul]

/-- A genuine off-diagonal shift does not alter the Schur determinant. -/
example (a s κ : ℝ) :
    (finiteSchurPeriodBlock 1 (fun _ _ => a) (fun _ => s) κ).det = a * κ := by
  rw [finiteSchurPeriodBlock_det, Matrix.det_fin_one]
