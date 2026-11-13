import ActualOriginalCochainHaar
import Lean
#print axioms ArithCoh.Faltings.ActualRR.actualSurfaceCochainHaar_original_readback
#print axioms ArithCoh.Faltings.ActualRR.actualSurfaceH1Torsion_finite
#print axioms ArithCoh.Faltings.ActualRR.actualSurfaceH0Original
#print axioms ArithCoh.Faltings.ActualRR.actualSurfaceH1Original
#check @ArithCoh.Faltings.ActualRR.actualSurfaceCochainHaar_original_readback
#check @ArithCoh.Faltings.ActualRR.actualSurfaceH0Original
#check @ArithCoh.Faltings.ActualRR.actualSurfaceH1Original
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let n := ``ArithCoh.Faltings.ActualRR.actualSurfaceCochainHaar_original_readback
    let info ← getConstInfo n
    forallTelescopeReducing info.type fun xs body => do
      unless xs.size == 41 do throwError "unexpected scope inputs {xs.size}"
      unless ← isProp body do throwError "not Prop"
      unless body.getAppFn.isConstOf ``Eq do throwError "not literal χ equality"
      for k in [``ArithCoh.Faltings.ActualRR.actualSurfaceDifferential,
        ``ArithCoh.Faltings.ActualRR.actualCohomologyHaarChi,
        ``ArithCoh.Faltings.ActualRR.actualZeroCochainRealization,
        ``ArithCoh.Faltings.ActualRR.actualOneCochainRealization] do
        unless (body.find? (fun e => e.isConstOf k)).isSome do throwError "missing actual term/χ map {k}"
      unless ((info.value?.get!).find? (fun e => e.isConstOf
        ``ArithCoh.Faltings.ActualRR.actualSurfaceH1Torsion_finite)).isSome do
          throwError "H1 torsion finiteness not PRODUCED"
      let chi ← getConstInfo ``ArithCoh.Faltings.ActualRR.actualCohomologyHaarChi
      unless ((chi.value?.get!).find? (fun e => e.isConstOf
        ``ArithCoh.Faltings.ActualRR.integralH1Torsion)).isSome do
          throwError "full H1 torsion lost in Haar definition"
      logInfo "PASS ORIGINAL surface cochain/Haar readback;actual original HR0/FULL HR1;H1torsion finiteness PRODUCED;exact41inputs/no scalar or increment premise;Haar realizations/measures remain explicit"
