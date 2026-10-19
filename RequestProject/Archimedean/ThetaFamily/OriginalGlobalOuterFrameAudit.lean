import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalOuterFrame

/-! Source-only full-type and axiom audit. Imports are source-bound accepted owners.
Run only after a separate exact gate handoff. This file itself is not yet checked. -/

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.universes true
set_option pp.fullNames true
set_option pp.maxSteps 1000000

#check @ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterOpen
#print axioms ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterOpen
#print ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterOpen

#check @ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterFixed
#print axioms ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterFixed
#print ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterFixed

#check @ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterFixed_inclusion
#print axioms ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterFixed_inclusion

#check @ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterFixed_isFrame
#print axioms ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterFixed_isFrame

#check @ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterFixed_restrict_inclusion
#print axioms ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterFixed_restrict_inclusion

#check @ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterMovingDual
#print axioms ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterMovingDual
#print ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterMovingDual

#check @ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterMovingDual_isFrame
#print axioms ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterMovingDual_isFrame

#check @ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterMovingDual_eval
#print axioms ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterMovingDual_eval

#check @ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterSection
#print axioms ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterSection
#print ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterSection

#check @ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterSection_isFrame
#print axioms ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterSection_isFrame

#check @ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterSection_restrict
#print axioms ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterSection_restrict
