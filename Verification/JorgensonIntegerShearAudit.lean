import RequestProject.Jorgenson.ForwardHumbertIntegerShear

open ArithCoh.Jorgenson.ForwardHumbert

#check integerShiftThetaTerm_phase
#check integerShiftThetaTerm_norm
#check integerShiftTheta_sector_summable
#check integerShiftTheta_summable
#check integerShiftTheta_odd_sector_zero
#check integerShiftTheta_factorization_even
#check integerShiftTheta_factorization_odd
#check integerShiftTheta_factorization
#check integerShiftTheta_jacobi_factorization

#print axioms integerShiftThetaTerm_phase
#print axioms integerShiftThetaTerm_norm
#print axioms integerShiftTheta_sector_summable
#print axioms integerShiftTheta_summable
#print axioms integerShiftTheta_odd_sector_zero
#print axioms integerShiftTheta_factorization_even
#print axioms integerShiftTheta_factorization_odd
#print axioms integerShiftTheta_factorization
#print axioms integerShiftTheta_jacobi_factorization

example (B D : ℂ) (hB : 0 < B.im) (hD : 0 < D.im) :
    integerShiftTheta B D (-3) = jacobiTheta₂ 0 B * jacobiTheta₂ 0 D := by
  rw [integerShiftTheta_jacobi_factorization B D (-3) hB hD]
  rw [if_neg (by decide : ¬ Even (-3 : ℤ)), add_zero]

example (B D : ℂ) (hB : 0 < B.im) (hD : 0 < D.im) :
    integerShiftTheta B D 0 = adaptedTheta B D := by
  apply tsum_congr
  intro p
  exact integerShiftThetaTerm_of_even B D 0 (by decide) p
