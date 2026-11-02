import RequestProject.Jorgenson.ForwardFlatTorusMetricCoordinates

open ArithCoh.Jorgenson.ForwardFlatTorus

#check flatPeriodCoordinateEquiv
#print axioms flatPeriodCoordinateEquiv
#check flatPeriodCoordinate_norm_sq
#print axioms flatPeriodCoordinate_norm_sq
#check flatPeriodGram_det
#print axioms flatPeriodGram_det
#check flatPeriodGram_mul_inverse
#print axioms flatPeriodGram_mul_inverse

example : (flatPeriodGram 0 1).det = 1 := by
  simpa using flatPeriodGram_det 0 1

example (p : ℝ × ℝ) : ‖flatPeriodCoordinate 0 1 p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  simpa using flatPeriodCoordinate_norm_sq 0 1 p
