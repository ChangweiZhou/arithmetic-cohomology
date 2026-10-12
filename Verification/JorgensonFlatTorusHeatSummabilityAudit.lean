import RequestProject.Jorgenson.ForwardFlatTorusHeatSummability

open ArithCoh.Jorgenson.ForwardFlatTorus

#check flatTorusCoercivity_pos
#check flatTorusEigenvalue_coercive
#check flatTorusEigenvalue_nonneg
#check flatTorusEigenvalue_eq_zero_iff
#check flatTorusFourierHeat_summable
#print axioms flatTorusCoercivity_pos
#print axioms flatTorusEigenvalue_coercive
#print axioms flatTorusEigenvalue_nonneg
#print axioms flatTorusEigenvalue_eq_zero_iff
#print axioms flatTorusFourierHeat_summable

example : 0 < flatTorusCoercivity 0 1 := flatTorusCoercivity_pos 0 1

example : Summable (fun k : Fin 2 → ℤ =>
    Real.exp (-1 * flatTorusEigenvalue 0 1 (k 0) (k 1))) :=
  flatTorusFourierHeat_summable 0 1 1 (by norm_num) (by norm_num)
