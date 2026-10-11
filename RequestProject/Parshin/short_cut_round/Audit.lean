import RequestProject.Parshin.short_cut_round

open Lean Elab Command
set_option maxHeartbeats 0



run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "SHORT_CUT_ROUND_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.short_cut_round.CanonicalOrders,
    `RequestProject.Parshin.short_cut_round.ModularBudget,
    `RequestProject.Parshin.short_cut_round.CanonicalMetric,
    `RequestProject.Parshin.short_cut_round.Growth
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
            throwError m!"SHORT_CUT_ROUND_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"SHORT_CUT_ROUND_EMPTY_MODULE {modules[i]!}"
    logInfo m!"SHORT_CUT_ROUND_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"SHORT_CUT_ROUND_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"SHORT_CUT_ROUND_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"SHORT_CUT_ROUND_AXIOMS {state.axioms.toList}"
  logInfo m!"SHORT_CUT_ROUND_TOTAL_DECLARATIONS {selected.size}"
  logInfo "SHORT_CUT_ROUND_KERNEL_PASSED"
