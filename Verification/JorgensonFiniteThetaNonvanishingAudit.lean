import RequestProject.Jorgenson.ForwardFiniteThetaNonvanishing

open ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators

#check finiteThetaTerm_pure_imaginary
#check finiteTheta_pure_imaginary_re_ge_one
#check finiteTheta_pure_imaginary_ne_zero
#print axioms finiteThetaTerm_pure_imaginary
#print axioms finiteTheta_pure_imaginary_re_ge_one
#print axioms finiteTheta_pure_imaginary_ne_zero

example : (∑' m : Fin 0 → ℤ,
    finiteThetaTerm 0 (fun _ => Complex.I * ((0 : ℝ) : ℂ)) m) ≠ 0 := by
  apply finiteTheta_pure_imaginary_ne_zero 0 (fun _ => 0) 1 (by norm_num)
  · intro m
    simp
  · rfl

example (a : ℝ) (ha : 0 < a) :
    (∑' m : Fin 1 → ℤ,
      finiteThetaTerm 1 (fun k => Complex.I * ((a * (k 0 : ℝ) ^ 2 : ℝ) : ℂ)) m) ≠ 0 := by
  apply finiteTheta_pure_imaginary_ne_zero 1 (fun k => a * (k 0 : ℝ) ^ 2) a ha
  · intro m
    simp
  · simp
