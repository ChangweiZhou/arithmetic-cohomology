import RequestProject.Parshin.PicardCompletedIntegralClosure.FractionFieldBridge

/-! Focused recursive kernel audit of the common-conductor fraction-field bridge. -/
open Lean Elab Command
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PICARD_FRACTION_FIELD_REQUIRES_PRIVATE_IMPORT_MODE"
  let modName : Name :=
    `RequestProject.Parshin.PicardCompletedIntegralClosure.FractionFieldBridge
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut selected : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if env.allImportedModuleNames[idx.toNat]! == modName then
        unless (env.checked.get.find? name).isSome do
          throwError m!"PICARD_FRACTION_FIELD_UNCHECKED {name}"
        selected := selected.push name
  if selected.isEmpty then
    throwError "PICARD_FRACTION_FIELD_EMPTY_MODULE"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PICARD_FRACTION_FIELD_UNVISITED {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PICARD_FRACTION_FIELD_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PICARD_FRACTION_FIELD_DECLARATIONS {selected.size}"
  logInfo m!"PICARD_FRACTION_FIELD_AXIOMS {state.axioms.toList}"
  logInfo "PICARD_FRACTION_FIELD_KERNEL_PASSED"
