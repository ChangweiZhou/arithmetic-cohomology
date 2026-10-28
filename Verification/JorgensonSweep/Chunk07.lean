import RequestProject.Jorgenson.ForwardSpinAssociatedDependentVectorBundle
import RequestProject.Jorgenson.ForwardSpinAssociatedDolbeaultAdjointModes
import RequestProject.Jorgenson.ForwardSpinAssociatedDolbeaultGluing
import RequestProject.Jorgenson.ForwardSpinAssociatedFiberLinearity
import RequestProject.Jorgenson.ForwardSpinAssociatedFiberModule
import RequestProject.Jorgenson.ForwardSpinAssociatedFirstSheetOpen
import RequestProject.Jorgenson.ForwardSpinAssociatedFlatCocycle
import RequestProject.Jorgenson.ForwardSpinAssociatedFlatTransitions
import RequestProject.Jorgenson.ForwardSpinAssociatedGeometricC2GraphTransport
import RequestProject.Jorgenson.ForwardSpinAssociatedHolomorphicTransitions
import RequestProject.Jorgenson.ForwardSpinAssociatedLocalCoefficientSections
import RequestProject.Jorgenson.ForwardSpinAssociatedLocalFrames
import RequestProject.Jorgenson.ForwardSpinAssociatedLocalHomeomorph
import RequestProject.Jorgenson.ForwardSpinAssociatedOpenQuotient
import RequestProject.Jorgenson.ForwardSpinAssociatedOriginalDeckL2Comparison
import RequestProject.Jorgenson.ForwardSpinAssociatedSectionL2Norm
import RequestProject.Jorgenson.ForwardSpinAssociatedSections
import RequestProject.Jorgenson.ForwardSpinAssociatedSignLine
import RequestProject.Jorgenson.ForwardSpinAssociatedTopologicalLine
import RequestProject.Jorgenson.ForwardSpinAssociatedUnitaryFlatTransition
import RequestProject.Jorgenson.ForwardSpinCoverDeckFourierCore
import RequestProject.Jorgenson.ForwardSpinCoverDeckGeometricFourier
import RequestProject.Jorgenson.ForwardSpinCoverDeckGeometricL2
import RequestProject.Jorgenson.ForwardSpinCoverDeckGraphNorm
import RequestProject.Jorgenson.ForwardSpinCoverDeterminantRatio
import RequestProject.Jorgenson.ForwardSpinCoverExactDeckKernel
import RequestProject.Jorgenson.ForwardSpinCoverHeatDirectSum
import RequestProject.Jorgenson.ForwardSpinCoverIndexCore
import RequestProject.Jorgenson.ForwardSpinCoverMellinDirectSum
import RequestProject.Jorgenson.ForwardSpinCoverOriginalDirichlet
import RequestProject.Jorgenson.ForwardSpinCoverParityIndex
import RequestProject.Jorgenson.ForwardSpinCoverPhysicalAreaPushforward
import RequestProject.Jorgenson.ForwardSpinCoverPhysicalBaseProjection
import RequestProject.Jorgenson.ForwardSpinCoverPhysicalClosedGraph
import RequestProject.Jorgenson.ForwardSpinCoverPhysicalClosedSpectral
import RequestProject.Jorgenson.ForwardSpinCoverPhysicalCoveringAtlas
import RequestProject.Jorgenson.ForwardSpinCoverPhysicalDolbeaultFourier
import RequestProject.Jorgenson.ForwardSpinCoverPhysicalDolbeaultFourierCore
import RequestProject.Jorgenson.ForwardSpinCoverPhysicalEuclideanArea
import RequestProject.Jorgenson.ForwardSpinCoverPhysicalExactTwoSheets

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
