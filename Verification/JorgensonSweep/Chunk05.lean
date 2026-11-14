import RequestProject.Jorgenson.ForwardOriginalCompletedMellinKroneckerCore
import RequestProject.Jorgenson.ForwardOriginalEllipticAuxiliaryZetaCore
import RequestProject.Jorgenson.ForwardOriginalEllipticCompletedMellinCore
import RequestProject.Jorgenson.ForwardOriginalEllipticCompletedMellinEpsteinCore
import RequestProject.Jorgenson.ForwardOriginalEllipticComplexLambertCore
import RequestProject.Jorgenson.ForwardOriginalEllipticComplexLambertEtaCore
import RequestProject.Jorgenson.ForwardOriginalEllipticCotangentNomeCore
import RequestProject.Jorgenson.ForwardOriginalEllipticEpsteinSpectralIndexCore
import RequestProject.Jorgenson.ForwardOriginalEllipticMellinFinitePartCore
import RequestProject.Jorgenson.ForwardOriginalEllipticMellinScaleDerivativeCore
import RequestProject.Jorgenson.ForwardOriginalEllipticNearZeroScalingCore
import RequestProject.Jorgenson.ForwardOriginalEllipticPoleClearedAnalyticCore
import RequestProject.Jorgenson.ForwardOriginalEllipticRawAuxiliaryScalingCore
import RequestProject.Jorgenson.ForwardOriginalEllipticRemainderEtaCore
import RequestProject.Jorgenson.ForwardOriginalEllipticResidualLambertCore
import RequestProject.Jorgenson.ForwardOriginalEllipticScalarZetaDefinitionsCore
import RequestProject.Jorgenson.ForwardOriginalEllipticScalarZetaMellinCore
import RequestProject.Jorgenson.ForwardOriginalEllipticSignedNomeRowsCore
import RequestProject.Jorgenson.ForwardOriginalFractionalRowResidualBoundCore
import RequestProject.Jorgenson.ForwardOriginalFractionalRowSandwichCore
import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinAllRowsCore
import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinFirstLimitCore
import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinRowExpressionCore
import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinSplitCore
import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinSummabilityCore
import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinZetaRowsCore
import RequestProject.Jorgenson.ForwardOriginalGeneralRowFinitePartCore
import RequestProject.Jorgenson.ForwardOriginalIntegerRowAtOneCore
import RequestProject.Jorgenson.ForwardOriginalIntegerRowResidualBoundCore
import RequestProject.Jorgenson.ForwardOriginalIntegerRowTanneryCore
import RequestProject.Jorgenson.ForwardOriginalIntegerShiftRowDefinitionCore
import RequestProject.Jorgenson.ForwardOriginalIntegerShiftRowSummabilityCore
import RequestProject.Jorgenson.ForwardOriginalJacobiGaussianCurvature
import RequestProject.Jorgenson.ForwardOriginalJacobiThetaMetricDescent
import RequestProject.Jorgenson.ForwardOriginalOuterRowMajorantsCore
import RequestProject.Jorgenson.ForwardOriginalRawScalarDeterminantEtaCore
import RequestProject.Jorgenson.ForwardOriginalRawScalarZetaDerivativeCore
import RequestProject.Jorgenson.ForwardOriginalScaledKroneckerPoleFinitePartCore
import RequestProject.Jorgenson.ForwardOriginalShiftedCotangentRowCore
import RequestProject.Jorgenson.ForwardOriginalSpinCoverHeatDirectSumCore

open Lean Meta Elab Command

partial def sweepBad (env : Environment) (n : Name) : StateM (Std.HashMap Name Bool) Bool := do
  if let some b := (← get).get? n then return b
  modify (·.insert n false)
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let b ← match env.find? n with
    | some (.axiomInfo _) => pure (!allowed.contains n)
    | some ci =>
      let deps := ci.type.getUsedConstants ++ (match ci.value? with | some v => v.getUsedConstants | none => #[])
      deps.anyM (sweepBad env)
    | none => pure false
  modify (·.insert n b)
  return b

elab "#jorgenson_axiom_sweep" : command => do
  let env ← getEnv
  let mut total := 0
  let mut bad : Array Name := #[]
  let mut cache : Std.HashMap Name Bool := {}
  for (n, ci) in env.constants.toList do
    if (`ArithCoh.Jorgenson).isPrefixOf n && !n.isInternal then
      match ci with
      | .thmInfo _ | .defnInfo _ =>
        total := total + 1
        let (b, c) := (sweepBad env n).run cache
        cache := c
        if b then bad := bad.push n
      | _ => pure ()
  logInfo m!"JORGENSON_SWEEP total={total} violations={bad.size}"
  for n in bad do
    let axs ← liftCoreM (Lean.collectAxioms n)
    logInfo m!"VIOLATION {n} : {axs}"

#jorgenson_axiom_sweep
