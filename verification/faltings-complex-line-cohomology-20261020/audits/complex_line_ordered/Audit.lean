import RequestProject.Archimedean.ComplexLineCohomologyFinite
import RequestProject.Archimedean.ThetaFamily.OrderedHeadFiveTermFromLineCohomology

/-! Source-only audit preparation. The actual producer receipts, shared donor
context and fresh audit gate remain required before any acceptance. -/

set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true
set_option pp.fullNames true

#check @ArithCoh.Archimedean.complexFibre_line_cohomology_finite
#print axioms ArithCoh.Archimedean.complexFibre_line_cohomology_finite

#check @ArithCoh.Archimedean.ThetaFamily.orderedHeadPulledTail_cohomology_finite
#print axioms ArithCoh.Archimedean.ThetaFamily.orderedHeadPulledTail_cohomology_finite

#check @ArithCoh.Archimedean.ThetaFamily.orderedHeadInsertionPullback_fiveTerm_of_projective_geometry
#print axioms ArithCoh.Archimedean.ThetaFamily.orderedHeadInsertionPullback_fiveTerm_of_projective_geometry

#check @ArithCoh.SheafCoh.abelianSheaf_hasExt
#print axioms ArithCoh.SheafCoh.abelianSheaf_hasExt

#check @ArithCoh.SheafCoh.abelianSheaf_enoughInjectives
#print axioms ArithCoh.SheafCoh.abelianSheaf_enoughInjectives

#print ArithCoh.Curves.baseHom
#print ArithCoh.Curves.HR
#print ArithCoh.Archimedean.complexFibre_line_cohomology_finite
#print ArithCoh.Archimedean.ThetaFamily.orderedHeadInsertionPullback_fiveTerm_of_projective_geometry
