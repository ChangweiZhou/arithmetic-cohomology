import RequestProject.Jorgenson.ForwardFlatTorusFourierModes
import RequestProject.Jorgenson.ForwardFlatTorusHalfFrequencyCore
import RequestProject.Jorgenson.ForwardFlatTorusHeatGrowth
import RequestProject.Jorgenson.ForwardFlatTorusHeatSummability
import RequestProject.Jorgenson.ForwardFlatTorusHeatSummabilityCore
import RequestProject.Jorgenson.ForwardFlatTorusMetricCoordinates
import RequestProject.Jorgenson.ForwardFlatTorusPeriodCell
import RequestProject.Jorgenson.ForwardFlatTorusSmoothClosure
import RequestProject.Jorgenson.ForwardFlatTorusSmoothGraph
import RequestProject.Jorgenson.ForwardFlatTorusSmoothPolynomial
import RequestProject.Jorgenson.ForwardFlatTorusSpinHalfSpectrum
import RequestProject.Jorgenson.ForwardFlatTorusSpinHeatSummabilityCore
import RequestProject.Jorgenson.ForwardFlatTorusSpinOriginalHeat
import RequestProject.Jorgenson.ForwardFlatTorusSpinOriginalHolonomy
import RequestProject.Jorgenson.ForwardFlatTorusTrigPolynomial
import RequestProject.Jorgenson.ForwardFlatTorusZeroMode
import RequestProject.Jorgenson.ForwardFlatTorusZetaInputs
import RequestProject.Jorgenson.ForwardGaussianLatticeMoment
import RequestProject.Jorgenson.ForwardGenusOneDeligneConstant
import RequestProject.Jorgenson.ForwardGenusOneWentworthConsistency
import RequestProject.Jorgenson.ForwardHeatPositiveDirichletSummability
import RequestProject.Jorgenson.ForwardHeatPositiveDirichletSummabilityCore
import RequestProject.Jorgenson.ForwardHeatPositiveFunctionIdentityCore
import RequestProject.Jorgenson.ForwardHeatPositiveMellinConvergence
import RequestProject.Jorgenson.ForwardHeatPositiveMellinConvergenceCore
import RequestProject.Jorgenson.ForwardHeatPositiveMellinDirichlet
import RequestProject.Jorgenson.ForwardHeatPositiveMellinDirichletCore
import RequestProject.Jorgenson.ForwardHeatSpectralControlCore
import RequestProject.Jorgenson.ForwardHeatSpectralCounting
import RequestProject.Jorgenson.ForwardHeatSpectralGap
import RequestProject.Jorgenson.ForwardHeatTwoTermCutoffMellinDirichletCore
import RequestProject.Jorgenson.ForwardHeatTwoTermExpansionRemainderCore
import RequestProject.Jorgenson.ForwardHeatTwoTermMellinRemainder
import RequestProject.Jorgenson.ForwardHeatTwoTermMellinRemainderCore
import RequestProject.Jorgenson.ForwardHeatZetaInterface
import RequestProject.Jorgenson.ForwardHilbertDiagonalAdjointSquare
import RequestProject.Jorgenson.ForwardHilbertDiagonalGraph
import RequestProject.Jorgenson.ForwardHilbertDiagonalSelfAdjoint
import RequestProject.Jorgenson.ForwardHumbertIntegerShear
import RequestProject.Jorgenson.ForwardHumbertShiftParity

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
