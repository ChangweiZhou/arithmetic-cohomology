import RequestProject.Parshin.OrderStrataWieferich

open Lean Elab Command
set_option maxHeartbeats 0



run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "ORDER_STRATA_WIEFERICH_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.OrderStrataWieferich.Valuations,
    `RequestProject.Parshin.OrderStrataWieferich.Orders,
    `RequestProject.Parshin.OrderStrataWieferich.Ledger,
    `RequestProject.Parshin.OrderStrataWieferich.Actual,
    `RequestProject.Parshin.OrderStrataWieferich.Primitive,
    `RequestProject.Parshin.OrderStrataWieferich.Criteria,
    `RequestProject.Parshin.OrderStrataWieferich.Bound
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
            throwError m!"ORDER_STRATA_WIEFERICH_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"ORDER_STRATA_WIEFERICH_EMPTY_MODULE {modules[i]!}"
    logInfo m!"ORDER_STRATA_WIEFERICH_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"ORDER_STRATA_WIEFERICH_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"ORDER_STRATA_WIEFERICH_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"ORDER_STRATA_WIEFERICH_AXIOMS {state.axioms.toList}"
  logInfo m!"ORDER_STRATA_WIEFERICH_TOTAL_DECLARATIONS {selected.size}"
  logInfo "ORDER_STRATA_WIEFERICH_KERNEL_PASSED"
