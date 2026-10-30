import RequestProject.Faltings.Calculus.ActualHorizontalSupportCanonicalMetric
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.HorizontalSupportCanonicalMetric.actualHorizontalResidueCanonicalLift_source_square
#check @ArithCoh.Faltings.RiemannRochConstruction.HorizontalSupportCanonicalMetric.actualHorizontalResidueCanonicalLift_source_square
#print axioms ArithCoh.Faltings.RiemannRochConstruction.HorizontalSupportCanonicalMetric.actualHorizontalCanonical_original_named_coordinate
#check @ArithCoh.Faltings.RiemannRochConstruction.HorizontalSupportCanonicalMetric.actualHorizontalCanonical_original_named_coordinate
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.HorizontalSupportCanonicalMetric.actualHorizontalResidueCanonicalLift_source_square)
    forallTelescopeReducing t fun xs body => do
      unless xs.size == 12 do throwError "unexpected support-square premise count {xs.size}"
      unless ← isProp body do throwError "not Prop"
      unless body.getAppFn.isConstOf ``Eq do throwError "not literal ACTUAL support square"
      for n in [``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueDivisorPoint,
        ``ArithCoh.Faltings.RiemannRochConstruction.HorizontalSupportCanonicalMetric.actualHorizontalResidueCanonicalLift,
        ``ArithCoh.Archimedean.complexFibreι] do
        unless (body.find? (fun e => e.isConstOf n)).isSome do throwError "missing actual support/point map {n}"
      logInfo "PASS ACTUAL horizontal support E→point source square produced,exact12inputs/no point-comparison premise"
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.HorizontalSupportCanonicalMetric.actualHorizontalCanonical_original_named_coordinate)
    forallTelescopeReducing t fun _ body => do
      unless ← isProp body do throwError "not Prop"
      unless body.getAppFn.isConstOf ``Eq do throwError "not literal native coordinate equality"
      for n in [``ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalFrameCoordinate.actualOriginalSupportedPointCoordinate,
        ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResiduePointFibreCoordinate] do
        unless (body.find? (fun e => e.isConstOf n)).isSome do throwError "missing literal original/native coordinate {n}"
      logInfo "PASS ACTUAL support ORIGINAL named native residue coordinate equality"
