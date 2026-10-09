import RequestProject.Parshin.IterationEighteen

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive declaration and recursive axiom audit of iteration 18. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "GENUS3_ITERATION18_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.IterationEighteen.ArithmeticLedger,
    `RequestProject.Parshin.IterationEighteen.JetCotangent,
    `RequestProject.Parshin.IterationEighteen.K4Graph,
    `RequestProject.Parshin.IterationEighteen.K4Incidence,
    `RequestProject.Parshin.IterationEighteen.K4Integrals,
    `RequestProject.Parshin.IterationEighteen.K4Local,
    `RequestProject.Parshin.IterationEighteen.K4Padic,
    `RequestProject.Parshin.IterationEighteen.K4Petri,
    `RequestProject.Parshin.IterationEighteen.K4Quartic,
    `RequestProject.Parshin.IterationEighteen.K4Smooth,
    `RequestProject.Parshin.IterationEighteen.LowDegreeQuotient,
    `RequestProject.Parshin.IterationEighteen.PetriBasis,
    `RequestProject.Parshin.IterationEighteen.QuadraticCoordinates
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
            throwError m!"GENUS3_ITERATION18_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"GENUS3_ITERATION18_EMPTY_MODULE {modules[i]!}"
    logInfo m!"GENUS3_ITERATION18_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"GENUS3_ITERATION18_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"GENUS3_ITERATION18_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"GENUS3_ITERATION18_AXIOMS {state.axioms.toList}"
  logInfo m!"GENUS3_ITERATION18_TOTAL_MODULES {modules.size}"
  logInfo m!"GENUS3_ITERATION18_TOTAL_DECLARATIONS {selected.size}"
  logInfo "GENUS3_ITERATION18_KERNEL_PASSED"
