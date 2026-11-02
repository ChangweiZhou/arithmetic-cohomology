import RequestProject.Jorgenson.ForwardFlatTorusComplexHomeomorph

open ArithCoh.Jorgenson.ForwardFlatTorus

#check flatComplexCoordinatesHom_isOpenMap
#print axioms flatComplexCoordinatesHom_isOpenMap
#check flatComplexQuotientEquiv_continuous
#print axioms flatComplexQuotientEquiv_continuous
#check flatComplexQuotientEquiv_isOpenMap
#print axioms flatComplexQuotientEquiv_isOpenMap
#check flatComplexQuotientHomeomorph
#print axioms flatComplexQuotientHomeomorph

example (a b : ℝ) (hb : b ≠ 0) (q : Fin 2 → UnitAddCircle) :
    flatComplexQuotientHomeomorph a b hb ((flatComplexQuotientHomeomorph a b hb).symm q) = q :=
  (flatComplexQuotientHomeomorph a b hb).apply_symm_apply q
