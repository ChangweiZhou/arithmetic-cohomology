import RequestProject.Parshin.CuspStress.Singular
import RequestProject.Parshin.CuspStress.NodeChart

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive declaration and recursive axiom audit of the cusp stress equation certificates. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "CUSP_STRESS_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.CuspStress.Algebra,
    `RequestProject.Parshin.CuspStress.Singular,
    `RequestProject.Parshin.CuspStress.NodeChart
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
            throwError m!"CUSP_STRESS_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"CUSP_STRESS_EMPTY_MODULE {modules[i]!}"
    logInfo m!"CUSP_STRESS_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"CUSP_STRESS_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"CUSP_STRESS_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"CUSP_STRESS_AXIOMS {state.axioms.toList}"
  logInfo m!"CUSP_STRESS_TOTAL_MODULES {modules.size}"
  logInfo m!"CUSP_STRESS_TOTAL_DECLARATIONS {selected.size}"
  logInfo "CUSP_STRESS_KERNEL_PASSED"
