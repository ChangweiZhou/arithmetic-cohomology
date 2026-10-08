import RequestProject.Parshin.PrymOneNodeComparison

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive kernel and transitive dependency audit for every declaration
in this iteration. Standard curve, cover and plumbing inputs remain explicit. This audit proves none of those inputs. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PRYM_ONE_NODE_COMPARISON_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.Parshin.PrymOneNodeComparison.DeterminantBridge,
    `RequestProject.Parshin.PrymOneNodeComparison.LocalCost,
    `RequestProject.Parshin.PrymOneNodeComparison.PetriBridge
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
            throwError m!"PRYM_ONE_NODE_COMPARISON_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"PRYM_ONE_NODE_COMPARISON_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"PRYM_ONE_NODE_COMPARISON_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PRYM_ONE_NODE_COMPARISON_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PRYM_ONE_NODE_COMPARISON_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PRYM_ONE_NODE_COMPARISON_AXIOMS {state.axioms.toList}"
  logInfo m!"PRYM_ONE_NODE_COMPARISON_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"PRYM_ONE_NODE_COMPARISON_TOTAL_DECLARATIONS {selected.size}"
  logInfo "PRYM_ONE_NODE_COMPARISON_KERNEL_PASSED"

#check ArithCoh.Parshin.PrymOneNodeComparison.complete_kernel_degree
#check ArithCoh.Parshin.PrymOneNodeComparison.discrepancy_full_remainder
#check ArithCoh.Parshin.PrymOneNodeComparison.complete_cost_expansion
#check ArithCoh.Parshin.PrymOneNodeComparison.positive_residual_obstruction
#check ArithCoh.Parshin.PrymOneNodeComparison.all_place_degree
#check ArithCoh.Parshin.PrymOneNodeComparison.simultaneous_reframe_degree
#check ArithCoh.Parshin.PrymOneNodeComparison.simultaneous_shift_no_saving

#check ArithCoh.Parshin.PrymOneNodeComparison.corrected_petri_kernel_cost
