import RequestProject.Parshin.CianiFullThickness

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive declaration and recursive axiom audit of the full-parameter Ciani thickness package. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "CIANI_FULL_THICKNESS_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.CianiFullThickness.Rotation,
    `RequestProject.Parshin.CianiFullThickness.Moving,
    `RequestProject.Parshin.CianiFullThickness.Size,
    `RequestProject.Parshin.CianiFullThickness.LogBudget,
    `RequestProject.Parshin.CianiFullThickness.Constants,
    `RequestProject.Parshin.CianiFullThickness.Ledger,
    `RequestProject.Parshin.CianiFullThickness.DenominatorBudgets,
    `RequestProject.Parshin.CianiFullThickness.ModularCost,
    `RequestProject.Parshin.CianiFullThickness.Transport,
    `RequestProject.Parshin.CianiFullThickness.QuotientAlgebra,
    `RequestProject.Parshin.CianiFullThickness.Consumer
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
            throwError m!"CIANI_FULL_THICKNESS_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"CIANI_FULL_THICKNESS_EMPTY_MODULE {modules[i]!}"
    logInfo m!"CIANI_FULL_THICKNESS_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"CIANI_FULL_THICKNESS_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"CIANI_FULL_THICKNESS_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"CIANI_FULL_THICKNESS_AXIOMS {state.axioms.toList}"
  logInfo m!"CIANI_FULL_THICKNESS_TOTAL_MODULES {modules.size}"
  logInfo m!"CIANI_FULL_THICKNESS_TOTAL_DECLARATIONS {selected.size}"
  logInfo "CIANI_FULL_THICKNESS_KERNEL_PASSED"
