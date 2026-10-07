import RequestProject.Archimedean.OriginalCurveSectionGeneration

/-!
Plain downstream audit of coordinate generation on the original projective
flat relative curve over `𝓞 K`. These checks expose the actual chart, scalar,
and coordinate-section types, the four endpoints, and the minimal reused
geometric and generation endpoints. There is no module header.

The scalar map uses the actual `C.f`; no smoothness or new dimension hypothesis
is imposed. Complex base change and analytic compactness remain outside this
algebraic chart statement.
-/

#check @ArithCoh.Curves.ProjectiveFlatRelativeCurve
#check @ArithCoh.Projective.standardOpen_isAffine
#check @AlgebraicGeometry.IsAffineOpen.preimage
#check @AlgebraicGeometry.Scheme.Hom.app_surjective
#check @ArithCoh.Projective.standardChartScalar
#check @ArithCoh.Projective.coordinateSection_adjoin_top
#check @ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveStandardOpen
#check @ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveChartScalar
#check @ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveCoordinateSection
#check @ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveStandardOpen_isAffine
#check @ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveSectionPullback_surjective
#check @ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveSectionPullback_standardChartScalar
#check @ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveCoordinateSection_adjoin_top

#print axioms ArithCoh.Curves.ProjectiveFlatRelativeCurve
#print axioms ArithCoh.Projective.standardOpen_isAffine
#print axioms AlgebraicGeometry.IsAffineOpen.preimage
#print axioms AlgebraicGeometry.Scheme.Hom.app_surjective
#print axioms ArithCoh.Projective.standardChartScalar
#print axioms ArithCoh.Projective.coordinateSection_adjoin_top
#print axioms ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveStandardOpen
#print axioms ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveChartScalar
#print axioms ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveCoordinateSection
#print axioms ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveStandardOpen_isAffine
#print axioms ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveSectionPullback_surjective
#print axioms ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveSectionPullback_standardChartScalar
#print axioms ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveCoordinateSection_adjoin_top
