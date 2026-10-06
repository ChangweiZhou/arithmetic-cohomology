import RequestProject.Archimedean.ProjectiveCoordinateGeneration

/-!
Exact declaration types and named axiom closures for the existing projective
coordinate fractions and the new arbitrary-dimensional chart-ring generation
proof. Scalars are the actual total-degree-zero polynomial ring. The new
results require only a commutative coefficient ring, with no domain or
nontriviality hypothesis, and assert no complex-base-change or analytic
compactness result.
-/

#check @ArithCoh.Projective.coordinateFraction
#check @ArithCoh.Projective.coordinateSection
#check @ArithCoh.Projective.coordinates_adjoin_top
#check @ArithCoh.Projective.coordinateFraction_val
#check @ArithCoh.Projective.coordinateMonomial_mem
#check @ArithCoh.Projective.coordinateFraction_prod_pow_val
#check @ArithCoh.Projective.coordinateMonomialFraction_eq_prod
#check @ArithCoh.Projective.coordinateFraction_adjoin_top

#print axioms ArithCoh.Projective.coordinateFraction
#print axioms ArithCoh.Projective.coordinateSection
#print axioms ArithCoh.Projective.coordinates_adjoin_top
#print axioms ArithCoh.Projective.coordinateFraction_val
#print axioms ArithCoh.Projective.coordinateMonomial_mem
#print axioms ArithCoh.Projective.coordinateFraction_prod_pow_val
#print axioms ArithCoh.Projective.coordinateMonomialFraction_eq_prod
#print axioms ArithCoh.Projective.coordinateFraction_adjoin_top
