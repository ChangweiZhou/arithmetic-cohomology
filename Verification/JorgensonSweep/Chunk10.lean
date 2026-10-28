import RequestProject.Jorgenson.ForwardSquareMellinDerivative
import RequestProject.Jorgenson.ForwardSquareMellinDerivativeCore
import RequestProject.Jorgenson.ForwardSquareMellinScaleDerivative
import RequestProject.Jorgenson.ForwardSquareMellinScaleDerivativeCore
import RequestProject.Jorgenson.ForwardSquareOriginalSpectralDeterminantEta
import RequestProject.Jorgenson.ForwardSquareOriginalSpectralDeterminantEtaCore
import RequestProject.Jorgenson.ForwardSquarePositiveHeatDefinitionsCore
import RequestProject.Jorgenson.ForwardSquarePositiveHeatSummabilityCore
import RequestProject.Jorgenson.ForwardSquareSpectralZetaDirichlet
import RequestProject.Jorgenson.ForwardSquareSpectralZetaDirichletCore
import RequestProject.Jorgenson.ForwardSquareSpectrumIndexCore
import RequestProject.Jorgenson.ForwardSquareThetaCompletedMellin
import RequestProject.Jorgenson.ForwardSquareThetaCompletedMellinCore
import RequestProject.Jorgenson.ForwardSquareThetaFEPair
import RequestProject.Jorgenson.ForwardSquareThetaFEPairCore
import RequestProject.Jorgenson.ForwardSquareTorusHeatExpansion
import RequestProject.Jorgenson.ForwardSquareZetaRegularization
import RequestProject.Jorgenson.ForwardSquareZetaRegularizationCore
import RequestProject.Jorgenson.ForwardTateNodalCubic
import RequestProject.Jorgenson.ForwardTateThetaOneNode
import RequestProject.Jorgenson.ForwardThetaGaussian
import RequestProject.Jorgenson.ForwardThetaMetricCurvaturePolarization
import RequestProject.Jorgenson.ForwardThetaMetricLog
import RequestProject.Jorgenson.ForwardThetaPeriodLipschitz
import RequestProject.Jorgenson.ForwardThetaRemainder
import RequestProject.Jorgenson.ForwardThetaSchur
import RequestProject.Jorgenson.ForwardThetaTail
import RequestProject.Jorgenson.ForwardZetaPrimeNegOneAnchor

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
