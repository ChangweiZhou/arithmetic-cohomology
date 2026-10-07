import RequestProject.FiniteHermitian.ScalarRegressions

/-! Exact-type and named-axiom audit of the finite acyclic determinant
construction. This audit asserts no harmonic, geometric, or regularized result. -/

#check @ArithCoh.FiniteHermitian.detCoordinate
#check @ArithCoh.FiniteHermitian.detLineCoordinate
#check @ArithCoh.FiniteHermitian.detLineNorm_tmul
#check @ArithCoh.FiniteHermitian.detLineNorm_basis_independent
#check @ArithCoh.FiniteHermitian.acyclicContraction
#check @ArithCoh.FiniteHermitian.acyclicTrivialization
#check @ArithCoh.FiniteHermitian.acyclicTrivialization_basis_independent
#check @ArithCoh.FiniteHermitian.acyclicTrivialization_symm_one
#check @ArithCoh.FiniteHermitian.transportedAcyclicNorm_one
#check @ArithCoh.FiniteHermitian.transportedAcyclicNorm_rankOne
#check @ArithCoh.FiniteHermitian.scalarComplex_determinant_transport
#check @ArithCoh.FiniteHermitian.scalarComplex_one_norm
#check @ArithCoh.FiniteHermitian.scalarComplex_two_norm
#check @ArithCoh.FiniteHermitian.scalarComplex_unitPhase_norm
#check @ArithCoh.FiniteHermitian.scalarComplex_I_norm

#print axioms ArithCoh.FiniteHermitian.detCoordinate
#print axioms ArithCoh.FiniteHermitian.detLineCoordinate
#print axioms ArithCoh.FiniteHermitian.detLineNorm_tmul
#print axioms ArithCoh.FiniteHermitian.detLineNorm_basis_independent
#print axioms ArithCoh.FiniteHermitian.acyclicContraction
#print axioms ArithCoh.FiniteHermitian.acyclicTrivialization
#print axioms ArithCoh.FiniteHermitian.acyclicTrivialization_basis_independent
#print axioms ArithCoh.FiniteHermitian.acyclicTrivialization_symm_one
#print axioms ArithCoh.FiniteHermitian.transportedAcyclicNorm_one
#print axioms ArithCoh.FiniteHermitian.transportedAcyclicNorm_rankOne
#print axioms ArithCoh.FiniteHermitian.scalarComplex_determinant_transport
#print axioms ArithCoh.FiniteHermitian.scalarComplex_one_norm
#print axioms ArithCoh.FiniteHermitian.scalarComplex_two_norm
#print axioms ArithCoh.FiniteHermitian.scalarComplex_unitPhase_norm
#print axioms ArithCoh.FiniteHermitian.scalarComplex_I_norm
