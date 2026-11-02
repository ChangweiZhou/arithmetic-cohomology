import RequestProject.Jorgenson.ForwardSquareTorusHeatExpansion

open ArithCoh.Jorgenson.ForwardFlatTorus

#check squareTorusFourierHeat_eq_gaussian
#print axioms squareTorusFourierHeat_eq_gaussian
#check squareTorusFourierHeat_twoTerm
#print axioms squareTorusFourierHeat_twoTerm

example : |(∑' k : Fin 2 → ℤ, Real.exp (-(1 / (4 * Real.pi)) *
      flatTorusEigenvalue 0 1 (k 0) (k 1))) -
      (1 / (4 * Real.pi)) / (1 / (4 * Real.pi)) - 0| ≤
      (8 * (2 / (1 - Real.exp (-Real.pi))) ^ 2 * Real.exp Real.pi / Real.pi) *
        (1 / (4 * Real.pi)) :=
  squareTorusFourierHeat_twoTerm _ (one_div_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) le_rfl
