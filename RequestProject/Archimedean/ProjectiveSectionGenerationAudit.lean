import RequestProject.Archimedean.ProjectiveSectionGeneration

/-!
Plain downstream audit of actual projective chart section generation over the
scalars induced by the structure morphism. No module header is used, so these
checks inspect the named public declarations and their axiom closures.

The scope is the original standard projective chart over an arbitrary
commutative ring, in every dimension. Complex base change, closed-immersion
transport, bounded projective patches, and analytic compactness remain open.
-/

#check @ArithCoh.Projective.structureMap
#check @ArithCoh.Projective.constants
#check @ArithCoh.Projective.constants_bijective
#check @ArithCoh.Projective.coordinateFraction
#check @ArithCoh.Projective.coordinateSection
#check @ArithCoh.Projective.coordinateFraction_adjoin_top
#check @ArithCoh.Projective.basicSectionRingEquiv
#check @ArithCoh.Projective.basicSectionRingEquiv_symm
#check @ArithCoh.Projective.standardChartScalar
#check @ArithCoh.Projective.standardChartScalar_apply
#check @ArithCoh.Projective.basicOpen_ι_structureMap
#check @ArithCoh.Projective.standardChartScalar_eq_awayToSection
#check @ArithCoh.Projective.basicSectionRingEquiv_standardChartScalar
#check @ArithCoh.Projective.basicSectionRingEquiv_coordinateSection
#check @ArithCoh.Projective.coordinateSection_adjoin_top

#print axioms ArithCoh.Projective.structureMap
#print axioms ArithCoh.Projective.constants
#print axioms ArithCoh.Projective.constants_bijective
#print axioms ArithCoh.Projective.coordinateFraction
#print axioms ArithCoh.Projective.coordinateSection
#print axioms ArithCoh.Projective.coordinateFraction_adjoin_top
#print axioms ArithCoh.Projective.basicSectionRingEquiv
#print axioms ArithCoh.Projective.basicSectionRingEquiv_symm
#print axioms ArithCoh.Projective.standardChartScalar
#print axioms ArithCoh.Projective.standardChartScalar_apply
#print axioms ArithCoh.Projective.basicOpen_ι_structureMap
#print axioms ArithCoh.Projective.standardChartScalar_eq_awayToSection
#print axioms ArithCoh.Projective.basicSectionRingEquiv_standardChartScalar
#print axioms ArithCoh.Projective.basicSectionRingEquiv_coordinateSection
#print axioms ArithCoh.Projective.coordinateSection_adjoin_top
