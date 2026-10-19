import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalChart
import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalPoint

/-! Source-only full-type and axiom audit. Imports are source-bound accepted owners.
Run only after a separate exact gate handoff. This file itself is not yet checked. -/

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.universes true
set_option pp.fullNames true
set_option pp.maxSteps 1000000

#check @ArithCoh.Archimedean.ThetaFamily.originalDivisorGlobalFamily
#print axioms ArithCoh.Archimedean.ThetaFamily.originalDivisorGlobalFamily
#print ArithCoh.Archimedean.ThetaFamily.originalDivisorGlobalFamily

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.affineStructure_eq_fromSpec
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.affineStructure_eq_fromSpec

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.tensorToOneGraph
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.tensorToOneGraph
#print ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.tensorToOneGraph

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.tensorToOneGraph_isOpenImmersion
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.tensorToOneGraph_isOpenImmersion

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.tensorToOneGraph_first
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.tensorToOneGraph_first

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.tensorToOneGraph_projection
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.tensorToOneGraph_projection

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.tensorDiagonal_toOneGraph
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.tensorDiagonal_toOneGraph

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.tensorDiagonal_oneGraph_isPullback
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.tensorDiagonal_oneGraph_isPullback

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.tensorDiagonal_oneGraph_ideal
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.tensorDiagonal_oneGraph_ideal

#check @ArithCoh.Archimedean.ThetaFamily.originalDivisorPairPoint
#print axioms ArithCoh.Archimedean.ThetaFamily.originalDivisorPairPoint
#print ArithCoh.Archimedean.ThetaFamily.originalDivisorPairPoint

#check @ArithCoh.Archimedean.ThetaFamily.originalDivisorPairPoint_first
#print axioms ArithCoh.Archimedean.ThetaFamily.originalDivisorPairPoint_first

#check @ArithCoh.Archimedean.ThetaFamily.originalDivisorPairPoint_projection
#print axioms ArithCoh.Archimedean.ThetaFamily.originalDivisorPairPoint_projection

#check @ArithCoh.Archimedean.ThetaFamily.originalDivisorFamilyFibre
#print axioms ArithCoh.Archimedean.ThetaFamily.originalDivisorFamilyFibre
#print ArithCoh.Archimedean.ThetaFamily.originalDivisorFamilyFibre

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.productPoint_toOneGraph
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.productPoint_toOneGraph
