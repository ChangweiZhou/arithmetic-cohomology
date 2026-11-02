import RequestProject.Jorgenson.ForwardSquareGaussianExpansion

open ArithCoh.Jorgenson.ForwardThetaGaussian

#check squareGaussian_largeTime
#print axioms squareGaussian_largeTime
#check squareGaussian_smallTime_twoTerm
#print axioms squareGaussian_smallTime_twoTerm

example : |(∑' m : Fin 2 → ℤ, finiteLatticeGaussian 2 (fun _ => 0) 1 m) - 1| ≤
    2 * (2 / (1 - Real.exp (-Real.pi))) ^ 2 * Real.exp Real.pi / Real.pi ^ 2 := by
  simpa using squareGaussian_smallTime_twoTerm 1 (by norm_num) le_rfl
