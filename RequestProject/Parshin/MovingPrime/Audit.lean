import RequestProject.Parshin.MovingPrime

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive declaration and recursive axiom audit of Picard invariant normalization. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "MOVING_PRIME_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.MovingPrime.Cyclotomic,
    `RequestProject.Parshin.MovingPrime.Triples,
    `RequestProject.Parshin.MovingPrime.RadicalLadder,
    `RequestProject.Parshin.MovingPrime.StewartYu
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
            throwError m!"MOVING_PRIME_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"MOVING_PRIME_EMPTY_MODULE {modules[i]!}"
    logInfo m!"MOVING_PRIME_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"MOVING_PRIME_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"MOVING_PRIME_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"MOVING_PRIME_AXIOMS {state.axioms.toList}"
  logInfo m!"MOVING_PRIME_TOTAL_MODULES {modules.size}"
  logInfo m!"MOVING_PRIME_TOTAL_DECLARATIONS {selected.size}"
  logInfo "MOVING_PRIME_KERNEL_PASSED"
