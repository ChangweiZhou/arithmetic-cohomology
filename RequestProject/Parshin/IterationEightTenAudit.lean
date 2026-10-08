import RequestProject.Parshin.IterationEightTen

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive kernel/transitive axiom audit of the iterations VIII--X implementation. -/
run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "ITERATION_EIGHT_TEN_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.Parshin.HodgeUniform.Equation,
    `RequestProject.Parshin.HodgeUniform.Roots,
    `RequestProject.Parshin.HodgeUniform.Derivatives,
    `RequestProject.Parshin.HodgeUniform.Residues,
    `RequestProject.Parshin.HodgeUniform.FamilyBudget,
    `RequestProject.Parshin.HodgeUniform.Closure,
    `RequestProject.Parshin.RationalBoundary.Projective,
    `RequestProject.Parshin.CyclicQuartic.Geometry,
    `RequestProject.Parshin.CyclicQuartic.BoundaryBudget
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
            throwError m!"ITERATION_EIGHT_TEN_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"ITERATION_EIGHT_TEN_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"ITERATION_EIGHT_TEN_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"ITERATION_EIGHT_TEN_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"ITERATION_EIGHT_TEN_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"ITERATION_EIGHT_TEN_AXIOMS {state.axioms.toList}"
  logInfo m!"ITERATION_EIGHT_TEN_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"ITERATION_EIGHT_TEN_TOTAL_DECLARATIONS {selected.size}"
  logInfo "ITERATION_EIGHT_TEN_KERNEL_PASSED"
