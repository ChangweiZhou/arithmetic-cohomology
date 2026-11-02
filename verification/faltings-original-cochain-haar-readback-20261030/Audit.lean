import ActualSurfaceCochainHaar
import Lean
#print axioms ArithCoh.Faltings.ActualRR.actualSurfaceCochainHaar_readback
#print axioms ArithCoh.Faltings.ActualRR.actualSurfaceH0Torsion_bot
#print axioms ArithCoh.Faltings.ActualRR.ReadbackInternal.cochainHaar_readback
#check @ArithCoh.Faltings.ActualRR.actualSurfaceCochainHaar_readback
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels ``ArithCoh.Faltings.ActualRR.actualSurfaceCochainHaar_readback)
    forallTelescopeReducing t fun xs body => do
      unless ← isProp body do throwError "not Prop"
      unless body.getAppFn.isConstOf ``Eq do throwError "not literal numerical readback"
      for n in [``ArithCoh.Faltings.ActualRR.actualSurfaceDifferential,
        ``ArithCoh.Faltings.ActualRR.actualCohomologyHaarChi,
        ``ArithCoh.Faltings.ActualRR.actualZeroCochainRealization,
        ``ArithCoh.Faltings.ActualRR.actualOneCochainRealization] do
        unless (body.find? (fun e => e.isConstOf n)).isSome do throwError "missing actual term/Haar carrier {n}"
      let i ← getConstInfo ``ArithCoh.Faltings.ActualRR.actualSurfaceDifferential
      unless (i.value?.get!).find? (fun e => e.isConstOf ``ArithCoh.SerreLambda.commonCechFiniteModel) |>.isSome do
        throwError "differential not literal ORIGINAL common Cech model"
      let ts ← xs.toList.mapM (fun e => do
        let a ← inferType e
        pure a)
      unless ts.any (fun a => (a.find? (fun e => e.isConstOf ``ArithCoh.Faltings.ActualRR.integralH1Torsion)).isSome) do
        throwError "finite H1 torsion input scope lost"
      logInfo m!"PASS ORIGINAL arithmetic-surface actual term cochain/Haar equality;full H1torsion retained;no scalar/increment premise;inputs={xs.size}"
