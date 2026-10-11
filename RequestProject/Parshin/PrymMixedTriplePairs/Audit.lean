import RequestProject.Parshin.PrymMixedTriplePairs.UnitMinor

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive declaration and recursive axiom audit of Picard invariant normalization. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PRYM_MIXED_TRIPLE_PAIRS_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.PrymMixedTriplePairs.Matrix,
    `RequestProject.Parshin.PrymMixedTriplePairs.UnitMinor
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
            throwError m!"PRYM_MIXED_TRIPLE_PAIRS_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"PRYM_MIXED_TRIPLE_PAIRS_EMPTY_MODULE {modules[i]!}"
    logInfo m!"PRYM_MIXED_TRIPLE_PAIRS_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PRYM_MIXED_TRIPLE_PAIRS_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PRYM_MIXED_TRIPLE_PAIRS_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PRYM_MIXED_TRIPLE_PAIRS_AXIOMS {state.axioms.toList}"
  logInfo m!"PRYM_MIXED_TRIPLE_PAIRS_TOTAL_MODULES {modules.size}"
  logInfo m!"PRYM_MIXED_TRIPLE_PAIRS_TOTAL_DECLARATIONS {selected.size}"
  logInfo "PRYM_MIXED_TRIPLE_PAIRS_KERNEL_PASSED"
