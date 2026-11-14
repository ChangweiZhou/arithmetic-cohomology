import RequestProject.Jorgenson.ForwardSpinCoverPhysicalFourierBasis
import RequestProject.Jorgenson.ForwardSpinCoverPhysicalHomothety
import RequestProject.Jorgenson.ForwardSpinCoverPhysicalL2
import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddClosed
import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddDolbeaultDense
import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddDolbeaultFourier
import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddDolbeaultFourierCore
import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddL2
import RequestProject.Jorgenson.ForwardSpinCoverPhysicalQuotient
import RequestProject.Jorgenson.ForwardSpinCoverPhysicalTwoSheetCharts
import RequestProject.Jorgenson.ForwardSpinCoverRawScalarDeterminantEta
import RequestProject.Jorgenson.ForwardSpinCoverReducedDirichlet
import RequestProject.Jorgenson.ForwardSpinCoverReducedPeriodSpectrum
import RequestProject.Jorgenson.ForwardSpinCoverReducedPoleClear
import RequestProject.Jorgenson.ForwardSpinCoverSpectralControl
import RequestProject.Jorgenson.ForwardSpinCoverThreeTwistedEta
import RequestProject.Jorgenson.ForwardSpinDolbeaultSymbolZetaScaling
import RequestProject.Jorgenson.ForwardSpinEllipticDualGaussian
import RequestProject.Jorgenson.ForwardSpinEllipticDualGaussianCore
import RequestProject.Jorgenson.ForwardSpinEllipticDualGaussianTailCore
import RequestProject.Jorgenson.ForwardSpinEllipticHeatTwoTerm
import RequestProject.Jorgenson.ForwardSpinEllipticHeatTwoTermCore
import RequestProject.Jorgenson.ForwardSpinEllipticIndexTwoCovers
import RequestProject.Jorgenson.ForwardSpinEllipticOriginalDiskCharts
import RequestProject.Jorgenson.ForwardSpinEllipticOriginalHolomorphicOverlap
import RequestProject.Jorgenson.ForwardSpinEllipticPoissonAlgebra
import RequestProject.Jorgenson.ForwardSpinEllipticPoissonAlgebraCore
import RequestProject.Jorgenson.ForwardSpinEllipticPoissonFubini
import RequestProject.Jorgenson.ForwardSpinEllipticPoissonFubiniCore
import RequestProject.Jorgenson.ForwardSpinEllipticSpectralControl
import RequestProject.Jorgenson.ForwardSpinEllipticSpectralControlCore
import RequestProject.Jorgenson.ForwardSpinEllipticTwoStagePoisson
import RequestProject.Jorgenson.ForwardSpinEllipticTwoStagePoissonCore
import RequestProject.Jorgenson.ForwardSpinEllipticZetaDirichlet
import RequestProject.Jorgenson.ForwardSpinEllipticZetaZero
import RequestProject.Jorgenson.ForwardSpinFlatDolbeaultOriginalSymbol
import RequestProject.Jorgenson.ForwardSpinFlatDolbeaultSymbolCore
import RequestProject.Jorgenson.ForwardSpinIntegerParitySummation
import RequestProject.Jorgenson.ForwardSpinPairedHeatCore
import RequestProject.Jorgenson.ForwardSpinPhysicalCoverCarrier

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
