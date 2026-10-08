import RequestProject.Parshin.PrymAllRational

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive kernel and transitive dependency audit for every declaration
in this iteration. Standard geometric and analytic realization hypotheses
remain explicit; the audit does not prove those hypotheses. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "ALL_RATIONAL_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.Parshin.PrymAllRational.FactorLower,
    `RequestProject.Parshin.PrymAllRational.Proximity,
    `RequestProject.Parshin.PrymAllRational.Normalization,
    `RequestProject.Parshin.PrymAllRational.Analytic,
    `RequestProject.Parshin.PrymAllRational.LocalNode,
    `RequestProject.Parshin.PrymAllRational.Gluing,
    `RequestProject.Parshin.PrymAllRational.Closure,
    `RequestProject.Parshin.PrymAllRational.Arithmetic,
    `RequestProject.Parshin.PrymAllRational.NumberField,
    `RequestProject.Parshin.PrymAllRational.Limits,
    `RequestProject.Parshin.PrymAllRational.Results,
    `RequestProject.Parshin.PrymAllRational.SequenceResults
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
            throwError m!"ALL_RATIONAL_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"ALL_RATIONAL_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"ALL_RATIONAL_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"ALL_RATIONAL_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"ALL_RATIONAL_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"ALL_RATIONAL_AXIOMS {state.axioms.toList}"
  logInfo m!"ALL_RATIONAL_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"ALL_RATIONAL_TOTAL_DECLARATIONS {selected.size}"
  logInfo "ALL_RATIONAL_KERNEL_PASSED"
