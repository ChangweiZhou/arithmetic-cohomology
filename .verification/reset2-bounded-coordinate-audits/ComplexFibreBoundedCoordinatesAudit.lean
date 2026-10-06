import RequestProject.Archimedean.ComplexFibreBoundedCoordinates

/-!
Plain downstream audit of the actual standard-affine-open coordinate map,
its closed embedding, its bounded compact subset, and its compact global image.
Every new public declaration has one type check and one named axiom query.
The minimal reused endpoints expose the existing scalar action, actual ratio
generation and affineness, the genuine point homeomorphism and evaluation,
and the explicitly installed global topology and continuous actual inclusion.

The generic generator lemmas have a separate audit. No finite bounded cover,
total analytic compactness, smoothness, or Dolbeault conclusion is claimed.
There is no module header.
-/

#check @ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation
#check @ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation_apply
#check @ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation_eq_coordinateEvaluation
#check @ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation_isClosedEmbedding
#check @ArithCoh.Archimedean.complexFibreCurveBoundedCoordinates_isCompact
#check @ArithCoh.Archimedean.complexFibreCurveBoundedCoordinates_image_isCompact
#check @ArithCoh.Archimedean.affineSectionAlgebra
#check @ArithCoh.Archimedean.complexFibreCurveCoordinateSection_adjoin_top
#check @ArithCoh.Archimedean.complexFibreCurveChart_isAffineOpen
#check @ArithCoh.Archimedean.AffineSchemePoint.homeomorphAffineComplexPoint
#check @ArithCoh.Archimedean.AffineSchemePoint.toAffineComplexPoint_apply
#check @ArithCoh.Archimedean.complexRationalPointTopology
#check @ArithCoh.Archimedean.ComplexFibreAffinePoint.continuous_toComplexRationalPoint

#print axioms ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation
#print axioms ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation_apply
#print axioms ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation_eq_coordinateEvaluation
#print axioms ArithCoh.Archimedean.complexFibreCurveCoordinateEvaluation_isClosedEmbedding
#print axioms ArithCoh.Archimedean.complexFibreCurveBoundedCoordinates_isCompact
#print axioms ArithCoh.Archimedean.complexFibreCurveBoundedCoordinates_image_isCompact
#print axioms ArithCoh.Archimedean.affineSectionAlgebra
#print axioms ArithCoh.Archimedean.complexFibreCurveCoordinateSection_adjoin_top
#print axioms ArithCoh.Archimedean.complexFibreCurveChart_isAffineOpen
#print axioms ArithCoh.Archimedean.AffineSchemePoint.homeomorphAffineComplexPoint
#print axioms ArithCoh.Archimedean.AffineSchemePoint.toAffineComplexPoint_apply
#print axioms ArithCoh.Archimedean.complexRationalPointTopology
#print axioms ArithCoh.Archimedean.ComplexFibreAffinePoint.continuous_toComplexRationalPoint
