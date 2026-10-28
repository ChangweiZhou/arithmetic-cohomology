import RequestProject.Jorgenson.ForwardOriginalSpinCoverIndexCore
import RequestProject.Jorgenson.ForwardOriginalSpinCoverModesCore
import RequestProject.Jorgenson.ForwardOriginalSpinCoverParityCore
import RequestProject.Jorgenson.ForwardOriginalSpinCoverRemainderDirectSumCore
import RequestProject.Jorgenson.ForwardOriginalSpinCoverSpectralControlCore
import RequestProject.Jorgenson.ForwardOriginalSpinCoverTwoTermCore
import RequestProject.Jorgenson.ForwardOriginalSpinCoverZeroModeCore
import RequestProject.Jorgenson.ForwardOriginalSpinMellinRemainderAnalyticCore
import RequestProject.Jorgenson.ForwardOriginalSpinTwoTermExpansionCore
import RequestProject.Jorgenson.ForwardOriginalSpinZeroModeCore
import RequestProject.Jorgenson.ForwardOuterSeries
import RequestProject.Jorgenson.ForwardPeriodPerturbation
import RequestProject.Jorgenson.ForwardPlumbingCollar
import RequestProject.Jorgenson.ForwardPlumbingParameter
import RequestProject.Jorgenson.ForwardPolarizationInverse
import RequestProject.Jorgenson.ForwardRealGaussianSeriesCore
import RequestProject.Jorgenson.ForwardRiemannZetaDerivativeZero
import RequestProject.Jorgenson.ForwardRiemannZetaZeroRegularization
import RequestProject.Jorgenson.ForwardScalarSpectralAreaNormalization
import RequestProject.Jorgenson.ForwardSphereScalarSpectralInputs
import RequestProject.Jorgenson.ForwardSphereSpinZetaCore
import RequestProject.Jorgenson.ForwardSphereZetaContinuationCore
import RequestProject.Jorgenson.ForwardSphereZetaElementaryBounds
import RequestProject.Jorgenson.ForwardSphereZetaRemainder
import RequestProject.Jorgenson.ForwardSpinAssociatedBorelGauge
import RequestProject.Jorgenson.ForwardSpinAssociatedBorelHalfArea
import RequestProject.Jorgenson.ForwardSpinAssociatedBorelL2Representatives
import RequestProject.Jorgenson.ForwardSpinAssociatedBorelL2Unitary
import RequestProject.Jorgenson.ForwardSpinAssociatedBorelSectionL2
import RequestProject.Jorgenson.ForwardSpinAssociatedBorelSections
import RequestProject.Jorgenson.ForwardSpinAssociatedBorelTwoSheetL2
import RequestProject.Jorgenson.ForwardSpinAssociatedBundleCoordChange
import RequestProject.Jorgenson.ForwardSpinAssociatedBundleTrivialization
import RequestProject.Jorgenson.ForwardSpinAssociatedClosedDolbeaultAdjoint
import RequestProject.Jorgenson.ForwardSpinAssociatedClosedDolbeaultFromC2
import RequestProject.Jorgenson.ForwardSpinAssociatedContinuousNorm
import RequestProject.Jorgenson.ForwardSpinAssociatedDependentChartLinearity
import RequestProject.Jorgenson.ForwardSpinAssociatedDependentFiberBundle
import RequestProject.Jorgenson.ForwardSpinAssociatedDependentSections
import RequestProject.Jorgenson.ForwardSpinAssociatedDependentTotal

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
