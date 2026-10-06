import RequestProject.Archimedean.AlgebraicFibres

/-!
# Exact algebraic-fibre declaration and axiom audit

This audit prints the full declaration types, including every geometric input
and the NEW explicit generic-smoothness hypotheses. It covers actual scheme
base changes, projection squares, pullback-pasting comparison, algebraic
properness, conditional smoothness and smooth relative dimension one, actual
coefficient sheaf pullbacks and rank-one frames, and complex rational points.

The frozen implementation does not construct analytification, a topology on
complex rational points, a manifold, Dolbeault forms, currents, harmonic
reduction, spectral cutoffs, regularization, or a Quillen comparison. A clean
algebraic axiom audit must not be reported as any of those analytic results.
-/

#check @ArithCoh.Archimedean.genericBaseMap
#check @ArithCoh.Archimedean.complexEmbeddingMap
#check @ArithCoh.Archimedean.complexArithmeticBaseMap
#check @ArithCoh.Archimedean.complexArithmeticBaseMap_eq_spec
#check @ArithCoh.Archimedean.genericFibre
#check @ArithCoh.Archimedean.genericFibreι
#check @ArithCoh.Archimedean.genericFibreMap
#check @ArithCoh.Archimedean.genericFibre_condition
#check @ArithCoh.Archimedean.genericFibreMap_isProper
#check @ArithCoh.Archimedean.complexFibre
#check @ArithCoh.Archimedean.complexFibreToGeneric
#check @ArithCoh.Archimedean.complexFibreMap
#check @ArithCoh.Archimedean.complexFibreι
#check @ArithCoh.Archimedean.complexFibre_condition
#check @ArithCoh.Archimedean.complexFibre_arithmetic_condition
#check @ArithCoh.Archimedean.directComplexFibre
#check @ArithCoh.Archimedean.complexFibreDirectIso
#check @ArithCoh.Archimedean.complexFibreDirectIso_hom_fst
#check @ArithCoh.Archimedean.complexFibreDirectIso_hom_snd
#check @ArithCoh.Archimedean.complexFibreMap_isProper
#check @ArithCoh.Archimedean.complexFibreMap_smooth
#check @ArithCoh.Archimedean.complexFibreMap_smoothOfRelativeDimensionOne
#check @ArithCoh.Archimedean.genericLine
#check @ArithCoh.Archimedean.complexLine
#check @ArithCoh.Archimedean.genericLine_locallyRankOne
#check @ArithCoh.Archimedean.complexLine_locallyRankOne
#check @ArithCoh.Archimedean.complexLineIteratedPullbackIso
#check @ArithCoh.Archimedean.directComplexLine
#check @ArithCoh.Archimedean.complexLineDirectBaseChangeIso
#check @ArithCoh.Archimedean.ComplexRationalPoint
#check @ArithCoh.Archimedean.ComplexRationalPoint.toArithmetic
#check @ArithCoh.Archimedean.ComplexRationalPoint.toArithmetic_over

#print axioms ArithCoh.Archimedean.genericBaseMap
#print axioms ArithCoh.Archimedean.complexEmbeddingMap
#print axioms ArithCoh.Archimedean.complexArithmeticBaseMap
#print axioms ArithCoh.Archimedean.complexArithmeticBaseMap_eq_spec
#print axioms ArithCoh.Archimedean.genericFibre
#print axioms ArithCoh.Archimedean.genericFibreι
#print axioms ArithCoh.Archimedean.genericFibreMap
#print axioms ArithCoh.Archimedean.genericFibre_condition
#print axioms ArithCoh.Archimedean.genericFibreMap_isProper
#print axioms ArithCoh.Archimedean.complexFibre
#print axioms ArithCoh.Archimedean.complexFibreToGeneric
#print axioms ArithCoh.Archimedean.complexFibreMap
#print axioms ArithCoh.Archimedean.complexFibreι
#print axioms ArithCoh.Archimedean.complexFibre_condition
#print axioms ArithCoh.Archimedean.complexFibre_arithmetic_condition
#print axioms ArithCoh.Archimedean.directComplexFibre
#print axioms ArithCoh.Archimedean.complexFibreDirectIso
#print axioms ArithCoh.Archimedean.complexFibreDirectIso_hom_fst
#print axioms ArithCoh.Archimedean.complexFibreDirectIso_hom_snd
#print axioms ArithCoh.Archimedean.complexFibreMap_isProper
#print axioms ArithCoh.Archimedean.complexFibreMap_smooth
#print axioms ArithCoh.Archimedean.complexFibreMap_smoothOfRelativeDimensionOne
#print axioms ArithCoh.Archimedean.genericLine
#print axioms ArithCoh.Archimedean.complexLine
#print axioms ArithCoh.Archimedean.genericLine_locallyRankOne
#print axioms ArithCoh.Archimedean.complexLine_locallyRankOne
#print axioms ArithCoh.Archimedean.complexLineIteratedPullbackIso
#print axioms ArithCoh.Archimedean.directComplexLine
#print axioms ArithCoh.Archimedean.complexLineDirectBaseChangeIso
#print axioms ArithCoh.Archimedean.ComplexRationalPoint
#print axioms ArithCoh.Archimedean.ComplexRationalPoint.toArithmetic
#print axioms ArithCoh.Archimedean.ComplexRationalPoint.toArithmetic_over
