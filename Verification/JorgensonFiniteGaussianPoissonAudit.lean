import RequestProject.Jorgenson.ForwardFiniteGaussianPoisson

open ArithCoh.Jorgenson.ForwardThetaGaussian

#check zeroShiftGaussian_poisson
#check finiteLatticeGaussian_two_poisson
#check finiteLatticeGaussian_zero_antitone
#check finiteLatticeGaussian_two_smallTime
#print axioms zeroShiftGaussian_poisson
#print axioms finiteLatticeGaussian_two_poisson
#print axioms finiteLatticeGaussian_zero_antitone
#print axioms finiteLatticeGaussian_two_smallTime

example :
    (∑' m : Fin 2 → ℤ, finiteLatticeGaussian 2 (fun _ => 0) 1 m) ≤
      (2 / (1 - Real.exp (-Real.pi))) ^ 2 / 1 :=
  finiteLatticeGaussian_two_smallTime 1 (by norm_num) le_rfl

example :
    (∑' m : Fin 2 → ℤ, finiteLatticeGaussian 2 (fun _ => 0) 2 m) ≤
      ∑' m : Fin 2 → ℤ, finiteLatticeGaussian 2 (fun _ => 0) 1 m :=
  finiteLatticeGaussian_zero_antitone 2 (by norm_num) (by norm_num)
