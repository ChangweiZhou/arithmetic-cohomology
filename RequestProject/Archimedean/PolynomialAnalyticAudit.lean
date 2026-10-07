import RequestProject.Archimedean.PolynomialImplicit

/-!
Exact declaration types and named axiom closures for the concrete polynomial
algebra-to-analysis bridge.  The audited endpoints are actual evaluation
derivatives, an explicitly transposed algebraic Jacobian minor, its proved
invertibility, and local implicit solutions of actual presentation equations.

The implicit family's ambient parameter can be redundant.  This audit makes
no global atlas, proper-fibre, Dolbeault, harmonic, or regularization claim.
-/

#check @ArithCoh.Archimedean.polynomialFDeriv
#check @ArithCoh.Archimedean.polynomialFDeriv_apply
#check @ArithCoh.Archimedean.polynomialFDeriv_C
#check @ArithCoh.Archimedean.polynomialFDeriv_X
#check @ArithCoh.Archimedean.polynomialFDeriv_add
#check @ArithCoh.Archimedean.polynomialFDeriv_mul
#check @ArithCoh.Archimedean.hasFDerivAt_polynomialEval
#check @ArithCoh.Archimedean.fderiv_polynomialEval
#check @ArithCoh.Archimedean.polynomialFDeriv_single
#check @ArithCoh.Archimedean.polynomialMapFDeriv
#check @ArithCoh.Archimedean.polynomialMapFDeriv_apply
#check @ArithCoh.Archimedean.hasFDerivAt_polynomialMap
#check @ArithCoh.Archimedean.polynomialMapFDeriv_single
#check @ArithCoh.Archimedean.coordinateInclusion
#check @ArithCoh.Archimedean.coordinateInclusion_single
#check @ArithCoh.Archimedean.presentationPolynomials
#check @ArithCoh.Archimedean.presentationPoint
#check @ArithCoh.Archimedean.eval_presentationPolynomial
#check @ArithCoh.Archimedean.presentationPolynomials_vanish
#check @ArithCoh.Archimedean.presentationDerivativeMinor
#check @ArithCoh.Archimedean.hasFDerivAt_presentationEquations
#check @ArithCoh.Archimedean.hasFDerivAt_presentationSlice
#check @ArithCoh.Archimedean.presentationDerivativeMinor_matrix
#check @ArithCoh.Archimedean.presentationDerivativeMinor_det
#check @ArithCoh.Archimedean.presentationDerivativeMinor_det_isUnit
#check @ArithCoh.Archimedean.presentationDerivativeMinor_bijective
#check @ArithCoh.Archimedean.presentationDerivativeMinorEquiv
#check @ArithCoh.Archimedean.presentationDerivativeMinorEquiv_apply
#check @ArithCoh.Archimedean.presentationParameterLinear
#check @ArithCoh.Archimedean.presentationParameterLinear_apply
#check @ArithCoh.Archimedean.presentationEquationFamily
#check @ArithCoh.Archimedean.presentationEquationFamily_apply
#check @ArithCoh.Archimedean.presentationFamilyFDeriv
#check @ArithCoh.Archimedean.hasFDerivAt_presentationEquationFamily
#check @ArithCoh.Archimedean.contDiff_presentationEquationFamily
#check @ArithCoh.Archimedean.presentationFamilyFDeriv_inr
#check @ArithCoh.Archimedean.presentationEquationFamily_zero
#check @ArithCoh.Archimedean.isContDiffImplicitAt_presentationFamily
#check @ArithCoh.Archimedean.presentationImplicitSolution
#check @ArithCoh.Archimedean.contDiffAt_presentationImplicitSolution
#check @ArithCoh.Archimedean.presentationImplicitSolution_zero
#check @ArithCoh.Archimedean.presentationImplicitSolution_equation
#check @ArithCoh.Archimedean.presentationImplicitSolution_solves_relations
#check @ArithCoh.Archimedean.presentationImplicitSolution_locally_unique

#print axioms ArithCoh.Archimedean.polynomialFDeriv
#print axioms ArithCoh.Archimedean.polynomialFDeriv_apply
#print axioms ArithCoh.Archimedean.polynomialFDeriv_C
#print axioms ArithCoh.Archimedean.polynomialFDeriv_X
#print axioms ArithCoh.Archimedean.polynomialFDeriv_add
#print axioms ArithCoh.Archimedean.polynomialFDeriv_mul
#print axioms ArithCoh.Archimedean.hasFDerivAt_polynomialEval
#print axioms ArithCoh.Archimedean.fderiv_polynomialEval
#print axioms ArithCoh.Archimedean.polynomialFDeriv_single
#print axioms ArithCoh.Archimedean.polynomialMapFDeriv
#print axioms ArithCoh.Archimedean.polynomialMapFDeriv_apply
#print axioms ArithCoh.Archimedean.hasFDerivAt_polynomialMap
#print axioms ArithCoh.Archimedean.polynomialMapFDeriv_single
#print axioms ArithCoh.Archimedean.coordinateInclusion
#print axioms ArithCoh.Archimedean.coordinateInclusion_single
#print axioms ArithCoh.Archimedean.presentationPolynomials
#print axioms ArithCoh.Archimedean.presentationPoint
#print axioms ArithCoh.Archimedean.eval_presentationPolynomial
#print axioms ArithCoh.Archimedean.presentationPolynomials_vanish
#print axioms ArithCoh.Archimedean.presentationDerivativeMinor
#print axioms ArithCoh.Archimedean.hasFDerivAt_presentationEquations
#print axioms ArithCoh.Archimedean.hasFDerivAt_presentationSlice
#print axioms ArithCoh.Archimedean.presentationDerivativeMinor_matrix
#print axioms ArithCoh.Archimedean.presentationDerivativeMinor_det
#print axioms ArithCoh.Archimedean.presentationDerivativeMinor_det_isUnit
#print axioms ArithCoh.Archimedean.presentationDerivativeMinor_bijective
#print axioms ArithCoh.Archimedean.presentationDerivativeMinorEquiv
#print axioms ArithCoh.Archimedean.presentationDerivativeMinorEquiv_apply
#print axioms ArithCoh.Archimedean.presentationParameterLinear
#print axioms ArithCoh.Archimedean.presentationParameterLinear_apply
#print axioms ArithCoh.Archimedean.presentationEquationFamily
#print axioms ArithCoh.Archimedean.presentationEquationFamily_apply
#print axioms ArithCoh.Archimedean.presentationFamilyFDeriv
#print axioms ArithCoh.Archimedean.hasFDerivAt_presentationEquationFamily
#print axioms ArithCoh.Archimedean.contDiff_presentationEquationFamily
#print axioms ArithCoh.Archimedean.presentationFamilyFDeriv_inr
#print axioms ArithCoh.Archimedean.presentationEquationFamily_zero
#print axioms ArithCoh.Archimedean.isContDiffImplicitAt_presentationFamily
#print axioms ArithCoh.Archimedean.presentationImplicitSolution
#print axioms ArithCoh.Archimedean.contDiffAt_presentationImplicitSolution
#print axioms ArithCoh.Archimedean.presentationImplicitSolution_zero
#print axioms ArithCoh.Archimedean.presentationImplicitSolution_equation
#print axioms ArithCoh.Archimedean.presentationImplicitSolution_solves_relations
#print axioms ArithCoh.Archimedean.presentationImplicitSolution_locally_unique
