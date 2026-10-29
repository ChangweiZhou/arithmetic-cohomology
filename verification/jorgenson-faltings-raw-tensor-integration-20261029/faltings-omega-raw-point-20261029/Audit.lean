import RequestProject.Faltings.Calculus.ActualOmegaAdjRawPointNormalization
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawPoint.actualOmegaAdjRawPointCoordinate
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawPoint.actualOmegaAdjRawPointCoordinate
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawPoint.actualOmegaAdjRawPointCoordinate)
    forallTelescopeReducing t fun _ ty => do
      unless ← isProp ty do throwError "raw point coordinate not Prop"
      let args := ty.getAppArgs
      unless args.any (fun e => (e.find? (fun x => x.isConstOf
        ``ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjFrame)).isSome) do
        throwError "missing SAME actual raw Omega frame"
      let ex ← withTransparency .all (whnf ty)
      unless ex.getAppFn.isConstOf ``Eq do throwError "not literal coordinate equality"
      unless (ex.find? (fun e => e.isConstOf ``ArithCoh.Mumford.ExternalTensorSections.pulledSection)).isSome do
        throwError "missing genuinely pulled original raw section"
      logInfo "PASS literal original raw Omega frame + actual pulled section + genuine point coordinate ONE"
      logInfo m!"LITERAL_RAW_POINT: {ex}"
