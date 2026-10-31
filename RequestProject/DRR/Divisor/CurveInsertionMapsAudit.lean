import RequestProject.DRR.InsertionMaps.ExtensionDeterminant
import RequestProject.DRR.InsertionMaps.SmartTruncationExact
import RequestProject.DRR.InsertionMaps.DeterminantDataPullback
import RequestProject.DRR.InsertionMaps.DeterminantDataPullbackCore
import RequestProject.DRR.Divisor.CurveInsertionPairing

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive public/private/generated declaration audit of actual nonacyclic
integral insertion and geometric ambient realization at a fixed embedding.
This gate certifies no global Mumford, Quillen or complete DRR conclusion. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_NONACYCLIC_INSERTION_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.DRR.InsertionMaps.ExtensionModel,
    `RequestProject.DRR.InsertionMaps.ExtensionModelQuasiIso,
    `RequestProject.DRR.InsertionMaps.ExtensionSequence,
    `RequestProject.DRR.InsertionMaps.ExtensionDeterminant,
    `RequestProject.DRR.InsertionMaps.SmartTruncationExact,
    `RequestProject.DRR.InsertionMaps.ProjectiveCechExact,
    -- drr-branch merge: the facade re-exports its Core, which now holds the declarations.
    `RequestProject.DRR.InsertionMaps.DeterminantDataPullbackCore,
    `RequestProject.DRR.Divisor.CurveInsertionSequence,
    `RequestProject.DRR.Divisor.CurveInsertionMaps,
    `RequestProject.DRR.Divisor.CurveInsertionPairing
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts := Array.replicate modules.size 0
  let mut selected : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let moduleName := env.allImportedModuleNames[idx.toNat]!
      for i in [:modules.size] do
        if moduleName == modules[i]! then
          unless (env.checked.get.find? name).isSome do
            throwError m!"DRR_NONACYCLIC_INSERTION_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_NONACYCLIC_INSERTION_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_NONACYCLIC_INSERTION_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_NONACYCLIC_INSERTION_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_NONACYCLIC_INSERTION_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_NONACYCLIC_INSERTION_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_NONACYCLIC_INSERTION_TOTAL_MODULES {modules.size}"
  logInfo m!"DRR_NONACYCLIC_INSERTION_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_NONACYCLIC_INSERTION_KERNEL_PASSED"

#check ArithCoh.DRR.InsertionMaps.ExtensionModel.toMiddle_isQuasiIso
#check ArithCoh.DRR.InsertionMaps.ExtensionModel.middleModel
#check ArithCoh.DRR.InsertionMaps.ExtensionModel.finiteExtension_connecting
#check ArithCoh.DRR.InsertionMaps.ExtensionModel.augmentation_injection
#check ArithCoh.DRR.InsertionMaps.ExtensionModel.augmentation_projection
#check ArithCoh.DRR.InsertionMaps.ExtensionModel.connecting_square
#check ArithCoh.DRR.InsertionMaps.ExtensionModel.insertionToModel_targetChange
#check ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleProjection_surjective
#check ArithCoh.DRR.InsertionMaps.ProjectiveCech.smartExact
#check ArithCoh.DRR.Divisor.curveInsertionExact
#check ArithCoh.DRR.Divisor.curveInsertionExact_injection
#check ArithCoh.DRR.Divisor.curveInsertionExact_projection
#check ArithCoh.DRR.Divisor.curveInsertionMiddleModel
#check ArithCoh.DRR.Divisor.curveInsertionToModel_targetChange
#check ArithCoh.DRR.Divisor.arithmeticInsertion
#check ArithCoh.DRR.Divisor.arithmeticNegativeInsertionCrossEffect
