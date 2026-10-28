import RequestProject.Jorgenson.ForwardHumbertThetaFactorization
import RequestProject.Jorgenson.ForwardHumbertThetaReindex
import RequestProject.Jorgenson.ForwardHyperellipticAPeriods
import RequestProject.Jorgenson.ForwardHyperellipticAReciprocal
import RequestProject.Jorgenson.ForwardHyperellipticAffineJacobian
import RequestProject.Jorgenson.ForwardHyperellipticCentralAPeriodAnchor
import RequestProject.Jorgenson.ForwardHyperellipticChartOverlapEquiv
import RequestProject.Jorgenson.ForwardHyperellipticCollarFiniteConstant
import RequestProject.Jorgenson.ForwardHyperellipticFayConstantExact
import RequestProject.Jorgenson.ForwardHyperellipticHolomorphicDifferentials
import RequestProject.Jorgenson.ForwardHyperellipticInfinityChart
import RequestProject.Jorgenson.ForwardHyperellipticNodalGeometry
import RequestProject.Jorgenson.ForwardJacobiQBinomial
import RequestProject.Jorgenson.ForwardJacobiSeries
import RequestProject.Jorgenson.ForwardJacobiThetaNullEta
import RequestProject.Jorgenson.ForwardJacobiTripleProduct
import RequestProject.Jorgenson.ForwardKroneckerActualRemainderEta
import RequestProject.Jorgenson.ForwardKroneckerActualRowAtOne
import RequestProject.Jorgenson.ForwardKroneckerActualRowDomination
import RequestProject.Jorgenson.ForwardKroneckerGammaFactor
import RequestProject.Jorgenson.ForwardKroneckerGeneralContinuumScaling
import RequestProject.Jorgenson.ForwardKroneckerLambertLogProduct
import RequestProject.Jorgenson.ForwardKroneckerMonotoneError
import RequestProject.Jorgenson.ForwardKroneckerRationalRow
import RequestProject.Jorgenson.ForwardKroneckerRealComplexRowComparison
import RequestProject.Jorgenson.ForwardKroneckerRowContinuity
import RequestProject.Jorgenson.ForwardKroneckerRowExpressionCore
import RequestProject.Jorgenson.ForwardKroneckerRowExpressionFinitePart
import RequestProject.Jorgenson.ForwardKroneckerRowIntegral
import RequestProject.Jorgenson.ForwardKroneckerRowKernel
import RequestProject.Jorgenson.ForwardKroneckerRowRemainder
import RequestProject.Jorgenson.ForwardKroneckerRowSeriesDomination
import RequestProject.Jorgenson.ForwardKroneckerZetaPoleGamma
import RequestProject.Jorgenson.ForwardLpMeasureEquiv
import RequestProject.Jorgenson.ForwardNormalTail
import RequestProject.Jorgenson.ForwardOriginalAllScaleContinuumGammaCore
import RequestProject.Jorgenson.ForwardOriginalAllScaleHalfRowsCore
import RequestProject.Jorgenson.ForwardOriginalAllScaleRowContinuityCore
import RequestProject.Jorgenson.ForwardOriginalAuxiliaryZetaDerivativeCore
import RequestProject.Jorgenson.ForwardOriginalCompletedMellinEtaCore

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
