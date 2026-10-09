import RequestProject.Parshin.IterationTwentyOne

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive declaration and recursive axiom audit of iteration 21. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "GENUS3_ITERATION21_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.IterationTwentyOne.TwistedTorsion,
    `RequestProject.Parshin.IterationTwentyOne.CianiAlgebra,
    `RequestProject.Parshin.IterationTwentyOne.NodeJets,
    `RequestProject.Parshin.IterationTwentyOne.JacobianSupport,
    `RequestProject.Parshin.IterationTwentyOne.OddArithmetic,
    `RequestProject.Parshin.IterationTwentyOne.WeightedPetri,
    `RequestProject.Parshin.IterationTwentyOne.HodgeScaling,
    `RequestProject.Parshin.IterationTwentyOne.BoundaryGrowth,
    `RequestProject.Parshin.IterationTwentyOne.GlobalLedger,
    `RequestProject.Parshin.IterationTwentyOne.FamilyGate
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
            throwError m!"GENUS3_ITERATION21_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"GENUS3_ITERATION21_EMPTY_MODULE {modules[i]!}"
    logInfo m!"GENUS3_ITERATION21_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"GENUS3_ITERATION21_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"GENUS3_ITERATION21_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"GENUS3_ITERATION21_AXIOMS {state.axioms.toList}"
  logInfo m!"GENUS3_ITERATION21_TOTAL_MODULES {modules.size}"
  logInfo m!"GENUS3_ITERATION21_TOTAL_DECLARATIONS {selected.size}"
  logInfo "GENUS3_ITERATION21_KERNEL_PASSED"
