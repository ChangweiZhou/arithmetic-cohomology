import RequestProject.Archimedean.ThetaFamily.OneGraphQuotient

/-! Source-only full-type and axiom audit. Imports are source-bound accepted owners.
Run only after a separate exact gate handoff. This file itself is not yet checked. -/

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.universes true
set_option pp.fullNames true
set_option pp.maxSteps 1000000

#check @ArithCoh.Archimedean.ThetaFamily.oneGraphTotal
#print axioms ArithCoh.Archimedean.ThetaFamily.oneGraphTotal
#print ArithCoh.Archimedean.ThetaFamily.oneGraphTotal

#check @ArithCoh.Archimedean.ThetaFamily.oneGraphProjection
#print axioms ArithCoh.Archimedean.ThetaFamily.oneGraphProjection
#print ArithCoh.Archimedean.ThetaFamily.oneGraphProjection

#check @ArithCoh.Archimedean.ThetaFamily.oneGraphFirst
#print axioms ArithCoh.Archimedean.ThetaFamily.oneGraphFirst
#print ArithCoh.Archimedean.ThetaFamily.oneGraphFirst

#check @ArithCoh.Archimedean.ThetaFamily.oneGraphSection
#print axioms ArithCoh.Archimedean.ThetaFamily.oneGraphSection
#print ArithCoh.Archimedean.ThetaFamily.oneGraphSection

#check @ArithCoh.Archimedean.ThetaFamily.oneGraphSection_first
#print axioms ArithCoh.Archimedean.ThetaFamily.oneGraphSection_first

#check @ArithCoh.Archimedean.ThetaFamily.oneGraphSection_projection
#print axioms ArithCoh.Archimedean.ThetaFamily.oneGraphSection_projection

#check @ArithCoh.Archimedean.ThetaFamily.oneGraphSection_isClosed
#print axioms ArithCoh.Archimedean.ThetaFamily.oneGraphSection_isClosed
