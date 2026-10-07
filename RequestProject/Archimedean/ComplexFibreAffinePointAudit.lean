import RequestProject.Archimedean.ComplexFibreAffinePoints

/-!
Exact declaration types and named axiom closures for the affine point and
finite-section-presentation bridge on the already constructed complex fibre.
Local finite type comes from the proved properness of complexFibreMap C σ.
There is no new smoothness input and no analytic compactness conclusion.

This separate audit isolates the inherited arithmetic/S6 dependency. Its
compilation and axiom traversal must be checked under the ordinary resource
profile; importing the endpoints alone does not certify their axiom closures.
-/

#check @ArithCoh.Archimedean.complexFibreMap_locallyOfFiniteType
#check @ArithCoh.Archimedean.ComplexFibreAffinePoint
#check @ArithCoh.Archimedean.ComplexFibreAffinePoint.toComplexRationalPoint
#check @ArithCoh.Archimedean.ComplexFibreAffinePoint.toComplexRationalPoint_injective
#check @ArithCoh.Archimedean.complexFibreAffineSections_finitePresentation
#check @ArithCoh.Archimedean.complexFibreAffinePresentation
#check @ArithCoh.Archimedean.complexFibreAffinePointHomeomorph
#check @ArithCoh.Archimedean.complexFibreAffinePointHomeomorph_apply

#print axioms ArithCoh.Archimedean.complexFibreMap_locallyOfFiniteType
#print axioms ArithCoh.Archimedean.ComplexFibreAffinePoint
#print axioms ArithCoh.Archimedean.ComplexFibreAffinePoint.toComplexRationalPoint
#print axioms ArithCoh.Archimedean.ComplexFibreAffinePoint.toComplexRationalPoint_injective
#print axioms ArithCoh.Archimedean.complexFibreAffineSections_finitePresentation
#print axioms ArithCoh.Archimedean.complexFibreAffinePresentation
#print axioms ArithCoh.Archimedean.complexFibreAffinePointHomeomorph
#print axioms ArithCoh.Archimedean.complexFibreAffinePointHomeomorph_apply
