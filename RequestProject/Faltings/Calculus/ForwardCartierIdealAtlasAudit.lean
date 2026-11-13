import RequestProject.Faltings.Calculus.ForwardCartierIdealAtlas

/-!
# Faltings forward §2: intrinsic Cartier ideal/equation audit
Source-only driver. Verification requires pinned Lean typechecking and
kernel axiom output; creating this file is NOT a compilation receipt.
-/

#check ArithCoh.Faltings.Calculus.schemeCartierStalkIdeals
#check ArithCoh.Faltings.Calculus.schemeCartierEquationOfIdeal
#check ArithCoh.Faltings.Calculus.schemeCartierEquationOfIdeal_span
#check ArithCoh.Faltings.Calculus.schemeCartierPairIdeal_eq_sup
#check ArithCoh.Faltings.Calculus.schemeCartierIdealIntersectionLength
#check ArithCoh.Faltings.Calculus.schemeCartierIdealIntersectionLength_eq
#check ArithCoh.Faltings.Calculus.schemeCartierEquationOfIdeal_length
#check ArithCoh.Faltings.Calculus.schemeCartierMultiplicity_eq_of_same_ideals
#check ArithCoh.Faltings.Calculus.schemeResidueFiniteKernel_eq_of_same_ideals
#check ArithCoh.Faltings.Calculus.schemeResidueTotalKernel_eq_of_same_ideals
#check ArithCoh.Faltings.Calculus.schemeResidueArakelovPairing_eq_of_same_ideals
#check ArithCoh.Faltings.Calculus.schemeCartierGenerators_associated

#print axioms ArithCoh.Faltings.Calculus.schemeCartierEquationOfIdeal_span
#print axioms ArithCoh.Faltings.Calculus.schemeCartierPairIdeal_eq_sup
#print axioms ArithCoh.Faltings.Calculus.schemeCartierIdealIntersectionLength_eq
#print axioms ArithCoh.Faltings.Calculus.schemeCartierMultiplicity_eq_of_same_ideals
#print axioms ArithCoh.Faltings.Calculus.schemeResidueArakelovPairing_eq_of_same_ideals
#print axioms ArithCoh.Faltings.Calculus.schemeCartierGenerators_associated
