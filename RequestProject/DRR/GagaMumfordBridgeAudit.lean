import RequestProject.Archimedean.GagaFiniteRankBridge
import RequestProject.DRR.MumfordAbsoluteBridge
import RequestProject.Archimedean.GagaSerreDualityBridge
import RequestProject.DRR.MumfordCechBridge

/-!
# GAGA / Mumford absolute-DRR bridge axiom audit

Every named theorem below must retain only the kernel's standard axioms.
The mathematical hypotheses are *theorem parameters*, not declarations of
the requested GAGA/Mumford facts as axioms. See the implementation ledger.
-/

#print axioms ArithCoh.Archimedean.gagaH0LinearEquivOfFinrank
#print axioms ArithCoh.Archimedean.gagaH0LinearEquivOfFinrank_apply
#print axioms ArithCoh.Archimedean.gagaH0_surjective_of_finrank
#print axioms ArithCoh.Archimedean.gagaH1LinearEquivOfFinrank
#print axioms ArithCoh.Archimedean.gagaH1LinearEquivOfFinrank_apply
#print axioms ArithCoh.Archimedean.gagaComparisonDataOfFinranks

#print axioms ArithCoh.DRR.MumfordAbsoluteBridge.picard_normalization_of_system_triviality
#print axioms ArithCoh.DRR.MumfordAbsoluteBridge.curve_normalization_of_system_triviality
#print axioms ArithCoh.DRR.MumfordAbsoluteBridge.curve_normalization_of_global_mumford
#print axioms ArithCoh.DRR.MumfordAbsoluteBridge.absoluteRR_up_of_global_mumford
#print axioms ArithCoh.DRR.MumfordAbsoluteBridge.absoluteRR_down_of_global_mumford

#print axioms ArithCoh.Archimedean.serrePairing_naturality_h1_bijective
#print axioms ArithCoh.Archimedean.gagaH1_bijective_of_serre
#print axioms ArithCoh.Archimedean.gagaH1LinearEquivOfSerre
#print axioms ArithCoh.Archimedean.gagaComparisonDataOfSerre

#print axioms ArithCoh.DRR.MumfordCechBridge.curve_hodge_identification_of_cech
#print axioms ArithCoh.DRR.MumfordCechBridge.curve_normalization_of_cech_global_mumford
#print axioms ArithCoh.DRR.MumfordCechBridge.absoluteRR_up_of_cech_global_mumford
#print axioms ArithCoh.DRR.MumfordCechBridge.absoluteRR_down_of_cech_global_mumford
