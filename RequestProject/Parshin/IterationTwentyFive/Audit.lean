import RequestProject.Parshin.IterationTwentyFive

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive declaration and recursive axiom audit of iteration 25. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "GENUS3_ITERATION25_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.IterationTwentyFive.CurrentJump,
    `RequestProject.Parshin.IterationTwentyFive.EdgeIntegral,
    `RequestProject.Parshin.IterationTwentyFive.Banana,
    `RequestProject.Parshin.IterationTwentyFive.K4Slice,
    `RequestProject.Parshin.IterationTwentyFive.IntegralMonodromy,
    `RequestProject.Parshin.IterationTwentyFive.UniformArc,
    `RequestProject.Parshin.IterationTwentyFive.PacketSize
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
            throwError m!"GENUS3_ITERATION25_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"GENUS3_ITERATION25_EMPTY_MODULE {modules[i]!}"
    logInfo m!"GENUS3_ITERATION25_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"GENUS3_ITERATION25_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"GENUS3_ITERATION25_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"GENUS3_ITERATION25_AXIOMS {state.axioms.toList}"
  logInfo m!"GENUS3_ITERATION25_TOTAL_MODULES {modules.size}"
  logInfo m!"GENUS3_ITERATION25_TOTAL_DECLARATIONS {selected.size}"
  logInfo "GENUS3_ITERATION25_KERNEL_PASSED"
