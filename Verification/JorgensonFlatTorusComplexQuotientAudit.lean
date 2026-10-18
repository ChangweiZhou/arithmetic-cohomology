import RequestProject.Jorgenson.ForwardFlatTorusComplexQuotient

open ArithCoh.Jorgenson.ForwardFlatTorus

#check flatComplexCoordinatesHom_continuous
#print axioms flatComplexCoordinatesHom_continuous
#check flatComplexPeriodLattice_mem_iff
#print axioms flatComplexPeriodLattice_mem_iff
#check flatComplexCoordinatesHom_surjective
#print axioms flatComplexCoordinatesHom_surjective
#check flatComplexQuotientEquiv
#print axioms flatComplexQuotientEquiv

example (a b : ℝ) (hb : b ≠ 0) (m n : ℤ) :
    (m : ℂ) + ((a : ℂ) + (b : ℂ) * Complex.I) * (n : ℂ) ∈
      flatComplexPeriodLattice a b hb :=
  (flatComplexPeriodLattice_mem_iff a b hb _).mpr ⟨m, n, rfl⟩
