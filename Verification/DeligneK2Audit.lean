import RequestProject.Deligne.SymmAvoid

/-! Axiom audit for Deligne K2 (worker K): the moving lemma with avoidance on `P1Cover`s;
disjoint pairs after twisting; unconditional uniqueness of Deligne's symmetry on those pairs. -/

open ArithCoh.Deligne ArithCoh.Deligne.P1Cover

#print axioms P1Cover.avoid_eq
#print axioms P1Cover.isEmpty_movSec_of_degL_neg
#print axioms P1Cover.exists_disjoint_mov
#print axioms P1Cover.exists_mov_twist
#print axioms P1Cover.exists_disjoint_pair
#print axioms P1Cover.isDeligneSymm_unique_of_mov
#print axioms P1Cover.isDeligneSymm_eq_prSymmDeg
