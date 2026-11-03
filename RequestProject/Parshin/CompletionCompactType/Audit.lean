import RequestProject.Parshin.CompletionCompactType

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive declaration and recursive axiom audit of completion and compact type. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "COMPLETION_COMPACT_TYPE_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.CompletionCompactType.Algebra,
    `RequestProject.Parshin.CompletionCompactType.Correspondence,
    `RequestProject.Parshin.CompletionCompactType.Ledger,
    `RequestProject.Parshin.CompletionCompactType.Integral,
    `RequestProject.Parshin.CompletionCompactType.Torus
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
            throwError m!"COMPLETION_COMPACT_TYPE_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"COMPLETION_COMPACT_TYPE_EMPTY_MODULE {modules[i]!}"
    logInfo m!"COMPLETION_COMPACT_TYPE_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"COMPLETION_COMPACT_TYPE_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"COMPLETION_COMPACT_TYPE_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"COMPLETION_COMPACT_TYPE_AXIOMS {state.axioms.toList}"
  logInfo m!"COMPLETION_COMPACT_TYPE_TOTAL_MODULES {modules.size}"
  logInfo m!"COMPLETION_COMPACT_TYPE_TOTAL_DECLARATIONS {selected.size}"
  logInfo "COMPLETION_COMPACT_TYPE_KERNEL_PASSED"
