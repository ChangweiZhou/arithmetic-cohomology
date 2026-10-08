import RequestProject.Parshin.IterationFifteen

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive declaration and recursive axiom audit of iteration XV. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "GENUS3_ITERATION15_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.IterationFifteen.PencilAlgebra,
    `RequestProject.Parshin.IterationFifteen.Progression,
    `RequestProject.Parshin.IterationFifteen.CharacteristicTwo,
    `RequestProject.Parshin.IterationFifteen.Elimination,
    `RequestProject.Parshin.IterationFifteen.ConditionalBudget,
    `RequestProject.Parshin.IterationFifteen.PatchMass,
    `RequestProject.Parshin.IterationFifteen.PatchBounds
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
            throwError m!"GENUS3_ITERATION15_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"GENUS3_ITERATION15_EMPTY_MODULE {modules[i]!}"
    logInfo m!"GENUS3_ITERATION15_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"GENUS3_ITERATION15_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"GENUS3_ITERATION15_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"GENUS3_ITERATION15_AXIOMS {state.axioms.toList}"
  logInfo m!"GENUS3_ITERATION15_TOTAL_MODULES {modules.size}"
  logInfo m!"GENUS3_ITERATION15_TOTAL_DECLARATIONS {selected.size}"
  logInfo "GENUS3_ITERATION15_KERNEL_PASSED"
