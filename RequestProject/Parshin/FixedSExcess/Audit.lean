import RequestProject.Parshin.FixedSExcess

open Lean Elab Command
set_option maxHeartbeats 0



run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "FIXED_S_EXCESS_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.FixedSExcess.Separation,
    `RequestProject.Parshin.FixedSExcess.LTE,
    `RequestProject.Parshin.FixedSExcess.Exceptional,
    `RequestProject.Parshin.FixedSExcess.Size,
    `RequestProject.Parshin.FixedSExcess.YuInput,
    `RequestProject.Parshin.FixedSExcess.Reduction,
    `RequestProject.Parshin.FixedSExcess.Support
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
            throwError m!"FIXED_S_EXCESS_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"FIXED_S_EXCESS_EMPTY_MODULE {modules[i]!}"
    logInfo m!"FIXED_S_EXCESS_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"FIXED_S_EXCESS_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"FIXED_S_EXCESS_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"FIXED_S_EXCESS_AXIOMS {state.axioms.toList}"
  logInfo m!"FIXED_S_EXCESS_TOTAL_DECLARATIONS {selected.size}"
  logInfo "FIXED_S_EXCESS_KERNEL_PASSED"
