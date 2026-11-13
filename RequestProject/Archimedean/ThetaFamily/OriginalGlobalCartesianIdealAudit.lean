import RequestProject.Archimedean.ThetaFamily.OriginalOpenCartesianIdeal
import RequestProject.Archimedean.ThetaFamily.OriginalDivisorDiagonalIdeal

/-! Source-only full-type and axiom audit. Imports are source-bound accepted owners.
Run only after a separate exact gate handoff. This file itself is not yet checked. -/

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.universes true
set_option pp.fullNames true
set_option pp.maxSteps 1000000

#check @ArithCoh.Archimedean.ThetaFamily.originalOpenCartesianIdealIso
#print axioms ArithCoh.Archimedean.ThetaFamily.originalOpenCartesianIdealIso
#print ArithCoh.Archimedean.ThetaFamily.originalOpenCartesianIdealIso

#check @ArithCoh.Archimedean.ThetaFamily.originalOpenCartesianIdealIso_inclusion
#print axioms ArithCoh.Archimedean.ThetaFamily.originalOpenCartesianIdealIso_inclusion

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalDiagonalChartIdealIso
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalDiagonalChartIdealIso
#print ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalDiagonalChartIdealIso

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalDiagonalChartIdealIso_inclusion
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalDiagonalChartIdealIso_inclusion
