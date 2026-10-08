import RequestProject.Parshin.HodgePatch

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive kernel/transitive axiom audit of the iteration VII implementation. -/
run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "HODGE_PATCH_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.Parshin.HodgePatch.GramIntegral,
    `RequestProject.Parshin.HodgePatch.QuarticContraction,
    `RequestProject.Parshin.HodgePatch.C3Estimates,
    `RequestProject.Parshin.HodgePatch.C3Branches,
    `RequestProject.Parshin.HodgePatch.C3Arithmetic,
    `RequestProject.Parshin.HodgePatch.C3Residues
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
            throwError m!"HODGE_PATCH_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"HODGE_PATCH_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"HODGE_PATCH_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"HODGE_PATCH_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"HODGE_PATCH_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"HODGE_PATCH_AXIOMS {state.axioms.toList}"
  logInfo m!"HODGE_PATCH_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"HODGE_PATCH_TOTAL_DECLARATIONS {selected.size}"
  logInfo "HODGE_PATCH_KERNEL_PASSED"
