import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalDiagonalFrame
import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalFactors

/-! Source-only full-type and axiom audit. Imports are source-bound accepted owners.
Run only after a separate exact gate handoff. This file itself is not yet checked. -/

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.universes true
set_option pp.fullNames true
set_option pp.maxSteps 1000000

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalFrame_isFrameOn_image
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalFrame_isFrameOn_image

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDiagonalFrame
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDiagonalFrame
#print ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDiagonalFrame

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDiagonalFrame_isFrame
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDiagonalFrame_isFrame

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDiagonalFrame_inclusion
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDiagonalFrame_inclusion

#check @ArithCoh.Archimedean.ThetaFamily.originalGlobalDiagonalIdeal_isInvertible
#print axioms ArithCoh.Archimedean.ThetaFamily.originalGlobalDiagonalIdeal_isInvertible

#check @ArithCoh.Archimedean.ThetaFamily.originalGlobalMovingDual_locallyRankOne
#print axioms ArithCoh.Archimedean.ThetaFamily.originalGlobalMovingDual_locallyRankOne

#check @ArithCoh.Archimedean.ThetaFamily.originalGlobalFixedFactor_locallyRankOne
#print axioms ArithCoh.Archimedean.ThetaFamily.originalGlobalFixedFactor_locallyRankOne
