import RequestProject.Parshin.PicardNodeWeierstrass.QuadraticTraceNorm
open Lean Elab Command
set_option maxHeartbeats 0

/-! Kernel verification and exhaustive standard-axiom audit for the
quadratic coordinate integrality theorem. -/
run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PICARD_QUADRATIC_TRACE_NORM_REQUIRES_PRIVATE_IMPORT_MODE"
  let moduleName : Name :=
    `RequestProject.Parshin.PicardNodeWeierstrass.QuadraticTraceNorm
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut selected : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if env.allImportedModuleNames[idx.toNat]! == moduleName then
        unless (env.checked.get.find? name).isSome do
          throwError m!"PICARD_QUADRATIC_TRACE_NORM_UNCHECKED {name}"
        selected := selected.push name
  if selected.isEmpty then
    throwError "PICARD_QUADRATIC_TRACE_NORM_EMPTY"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PICARD_QUADRATIC_TRACE_NORM_UNVISITED {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PICARD_QUADRATIC_TRACE_NORM_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PICARD_QUADRATIC_TRACE_NORM_DECLARATIONS {selected.size}"
  logInfo m!"PICARD_QUADRATIC_TRACE_NORM_AXIOMS {state.axioms.toList}"
  logInfo "PICARD_QUADRATIC_TRACE_NORM_KERNEL_PASSED"
