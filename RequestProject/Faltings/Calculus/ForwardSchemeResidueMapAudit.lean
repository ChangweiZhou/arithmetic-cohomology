import RequestProject.Faltings.Calculus.ForwardSchemeResidueMap

/-!
# Faltings forward original RESIDUE FIELD MAP audit
Finite residue set is the explicit closed-point input; algebra
structure and finite-dimensionality are produced from the original
scheme morphism and the finite spanning set. Pending compiler/kernel.
-/

#check ArithCoh.Faltings.Calculus.originalSurfaceResidueFieldMap
#check ArithCoh.Faltings.Calculus.originalSurfaceResidueFieldMap_injective
#check ArithCoh.Faltings.Calculus.originalSurfaceResidueFieldAlgebra
#check ArithCoh.Faltings.Calculus.originalSurfaceResidueField_moduleFinite_of_finite
#check ArithCoh.Faltings.Calculus.originalSurfaceResidueField_card_pow_finrank

#print axioms ArithCoh.Faltings.Calculus.originalSurfaceResidueFieldMap_injective
#print axioms ArithCoh.Faltings.Calculus.originalSurfaceResidueField_moduleFinite_of_finite
#print axioms ArithCoh.Faltings.Calculus.originalSurfaceResidueField_card_pow_finrank
