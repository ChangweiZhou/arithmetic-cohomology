import RequestProject.Parshin.Genus3FromExamples
import RequestProject.Parshin.PrymFixedModelRealization.AffineSurface

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive kernel/transitive axiom audit for the seven new implementation
modules. Global M12 gluing and the universal graph classification remain
unproved and are not conclusions of this audit. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "GENUS3_EXAMPLES_AFFINE_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.Parshin.PrymFixedModelRealization.AffinePencil,
    `RequestProject.Parshin.PrymFixedModelRealization.AffineSurface,
    `RequestProject.Parshin.Genus3FromExamples.HeightBudget,
    `RequestProject.Parshin.Genus3FromExamples.WeightedRR,
    `RequestProject.Parshin.Genus3FromExamples.KummerGluing,
    `RequestProject.Parshin.Genus3FromExamples.HorizontalDifferences,
    `RequestProject.Parshin.Genus3FromExamples.SignExamples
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
            throwError m!"GENUS3_EXAMPLES_AFFINE_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"GENUS3_EXAMPLES_AFFINE_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"GENUS3_EXAMPLES_AFFINE_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"GENUS3_EXAMPLES_AFFINE_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"GENUS3_EXAMPLES_AFFINE_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"GENUS3_EXAMPLES_AFFINE_AXIOMS {state.axioms.toList}"
  logInfo m!"GENUS3_EXAMPLES_AFFINE_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"GENUS3_EXAMPLES_AFFINE_TOTAL_DECLARATIONS {selected.size}"
  logInfo "GENUS3_EXAMPLES_AFFINE_KERNEL_PASSED"

