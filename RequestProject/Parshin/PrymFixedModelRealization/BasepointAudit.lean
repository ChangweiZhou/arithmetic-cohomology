import RequestProject.Parshin.PrymFixedModelRealization.BasepointProducer

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive audit of all public, private and generated declarations
owned by the fixed-pencil basepoint realization. It checks kernel receipts
and transitive axioms. The global weighted-Proj family, direct images,
Cartier comparisons and metrics remain unconstructed. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "M12_BASEPOINTS_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.Parshin.PrymFixedModelRealization.BasepointSurface,
    `RequestProject.Parshin.PrymFixedModelRealization.BasepointLocal,
    `RequestProject.Parshin.PrymFixedModelRealization.BasepointCoordinates,
    `RequestProject.Parshin.PrymFixedModelRealization.BasepointCensus,
    `RequestProject.Parshin.PrymFixedModelRealization.BasepointProducer
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Array Nat := Array.replicate selectedModules.size 0
  let mut selected : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.allImportedModuleNames[idx.toNat]!
      for i in [:selectedModules.size] do
        if modName == selectedModules[i]! then
          unless (env.checked.get.find? name).isSome do
            throwError m!"M12_BASEPOINTS_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"M12_BASEPOINTS_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"M12_BASEPOINTS_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"M12_BASEPOINTS_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"M12_BASEPOINTS_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"M12_BASEPOINTS_AXIOMS {state.axioms.toList}"
  logInfo m!"M12_BASEPOINTS_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"M12_BASEPOINTS_TOTAL_DECLARATIONS {selected.size}"
  logInfo "M12_BASEPOINTS_KERNEL_PASSED"

#print axioms ArithCoh.Parshin.PrymFixedModelRealization.Basepoints.basepoint_regular_parameters
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.Basepoints.surfaceReesPresentation
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.Basepoints.surfaceCoordinateEquiv
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.Basepoints.normalizedBasepoints_card
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.Basepoints.frozen_basepoint_parameters
#check ArithCoh.Parshin.PrymFixedModelRealization.Basepoints.frozen_basepoint_parameters
#check ArithCoh.Parshin.PrymFixedModelRealization.Basepoints.normalizedBasepoints_card
