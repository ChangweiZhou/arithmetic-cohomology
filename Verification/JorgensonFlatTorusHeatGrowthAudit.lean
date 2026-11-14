import RequestProject.Jorgenson.ForwardFlatTorusHeatGrowth

open ArithCoh.Jorgenson.ForwardFlatTorus

#check flatTorusFourierHeat_smallTime
#print axioms flatTorusFourierHeat_smallTime

example (a b : ℝ) (hb : b ≠ 0) :
    (∑' k : Fin 2 → ℤ, Real.exp (-(Real.pi / flatTorusCoercivity a b) *
      flatTorusEigenvalue a b (k 0) (k 1))) ≤
      ((2 / (1 - Real.exp (-Real.pi))) ^ 2 * Real.pi /
        flatTorusCoercivity a b) / (Real.pi / flatTorusCoercivity a b) :=
  flatTorusFourierHeat_smallTime a b _ hb
    (div_pos Real.pi_pos (flatTorusCoercivity_pos a b)) le_rfl
