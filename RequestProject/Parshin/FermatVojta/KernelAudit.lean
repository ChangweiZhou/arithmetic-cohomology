import RequestProject.Parshin.FermatVojta

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive kernel and transitive dependency audit for every declaration
in this iteration. Standard arithmetic/geometric inputs and the conjectural field-Vojta
input remain explicit. This audit proves none of those inputs. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "FERMAT_VOJTA_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.Parshin.FermatVojta.CoverGeometry,
    `RequestProject.Parshin.FermatVojta.OrderLattice,
    `RequestProject.Parshin.FermatVojta.TraceDiscriminant,
    `RequestProject.Parshin.FermatVojta.LocalModel,
    `RequestProject.Parshin.FermatVojta.Obstruction,
    `RequestProject.Parshin.FermatVojta.LocalNormalization,
    `RequestProject.Parshin.FermatVojta.CoupledCounting,
    `RequestProject.Parshin.FermatVojta.ContactCounting,
    `RequestProject.Parshin.FermatVojta.Descent,
    `RequestProject.Parshin.FermatVojta.Quantifiers,
    `RequestProject.Parshin.FermatVojta.Results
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
            throwError m!"FERMAT_VOJTA_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"FERMAT_VOJTA_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"FERMAT_VOJTA_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"FERMAT_VOJTA_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"FERMAT_VOJTA_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"FERMAT_VOJTA_AXIOMS {state.axioms.toList}"
  logInfo m!"FERMAT_VOJTA_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"FERMAT_VOJTA_TOTAL_DECLARATIONS {selected.size}"
  logInfo "FERMAT_VOJTA_KERNEL_PASSED"
