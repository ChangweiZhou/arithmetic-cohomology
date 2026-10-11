import RequestProject.Parshin.AbelJacobiContact.Contact
import RequestProject.Parshin.AbelJacobiContact.LocalSeries
import RequestProject.Parshin.AbelJacobiContact.Rational

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive declaration and recursive axiom audit of Abel–Jacobi contact algebra. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "ABEL_JACOBI_CONTACT_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.AbelJacobiContact.Rational,
    `RequestProject.Parshin.AbelJacobiContact.LocalSeries,
    `RequestProject.Parshin.AbelJacobiContact.Contact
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
            throwError m!"ABEL_JACOBI_CONTACT_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"ABEL_JACOBI_CONTACT_EMPTY_MODULE {modules[i]!}"
    logInfo m!"ABEL_JACOBI_CONTACT_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"ABEL_JACOBI_CONTACT_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"ABEL_JACOBI_CONTACT_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"ABEL_JACOBI_CONTACT_AXIOMS {state.axioms.toList}"
  logInfo m!"ABEL_JACOBI_CONTACT_TOTAL_MODULES {modules.size}"
  logInfo m!"ABEL_JACOBI_CONTACT_TOTAL_DECLARATIONS {selected.size}"
  logInfo "ABEL_JACOBI_CONTACT_KERNEL_PASSED"
