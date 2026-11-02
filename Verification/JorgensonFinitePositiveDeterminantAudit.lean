import RequestProject.Jorgenson.ForwardFinitePositiveDeterminant

open ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators Matrix

#check finitePositiveQuadratic_det_ne_zero
#check finitePositiveQuadratic_det_pos
#print axioms finitePositiveQuadratic_det_ne_zero
#print axioms finitePositiveQuadratic_det_pos

example (A : Matrix (Fin 0) (Fin 0) ℝ) : 0 < A.det := by
  apply finitePositiveQuadratic_det_pos
  intro v hv
  exact (hv (Subsingleton.elim _ _)).elim

example (a : ℝ) (ha : 0 < a) :
    0 < Matrix.det (fun _ _ => a : Matrix (Fin 1) (Fin 1) ℝ) := by
  apply finitePositiveQuadratic_det_pos
  intro v hv
  have hv0 : v 0 ≠ 0 := by
    intro h
    apply hv
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa only [hi, Pi.zero_apply] using h
  simpa [pow_two, mul_assoc] using mul_pos ha (sq_pos_of_ne_zero hv0)
