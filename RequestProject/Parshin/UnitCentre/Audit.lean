import RequestProject.Parshin.UnitCentre

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive declaration and recursive axiom audit of Picard XLH. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "UNIT_CENTRE_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.UnitCentre.Algebra,
    `RequestProject.Parshin.UnitCentre.Fibres,
    `RequestProject.Parshin.UnitCentre.Evaluation,
    `RequestProject.Parshin.UnitCentre.Content,
    `RequestProject.Parshin.UnitCentre.Universal,
    `RequestProject.Parshin.UnitCentre.Infinity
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
            throwError m!"UNIT_CENTRE_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"UNIT_CENTRE_EMPTY_MODULE {modules[i]!}"
    logInfo m!"UNIT_CENTRE_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"UNIT_CENTRE_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"UNIT_CENTRE_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"UNIT_CENTRE_AXIOMS {state.axioms.toList}"
  logInfo m!"UNIT_CENTRE_TOTAL_MODULES {modules.size}"
  logInfo m!"UNIT_CENTRE_TOTAL_DECLARATIONS {selected.size}"
  logInfo "UNIT_CENTRE_KERNEL_PASSED"
