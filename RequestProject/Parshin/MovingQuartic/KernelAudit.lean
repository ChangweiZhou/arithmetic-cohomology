import RequestProject.Parshin.MovingQuartic

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive kernel/transitive axiom audit for the selected moving-quartic
results; external CAS diagnostics are not proof inputs to this audit. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "MOVING_QUARTIC_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.Parshin.MovingQuartic.TriangularCertificate,
    `RequestProject.Parshin.MovingQuartic.PrimeSpecialization,
    `RequestProject.Parshin.MovingQuartic.QuarticOverlap,
    `RequestProject.Parshin.MovingQuartic.CentralSingular,
    `RequestProject.Parshin.MovingQuartic.CentralProjective,
    `RequestProject.Parshin.MovingQuartic.PrimitiveBoundary,
    `RequestProject.Parshin.MovingQuartic.SimpleRootLift,
    `RequestProject.Parshin.MovingQuartic.FivePrimeCRT,
    `RequestProject.Parshin.MovingQuartic.FiveNodeChart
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
            throwError m!"MOVING_QUARTIC_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"MOVING_QUARTIC_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"MOVING_QUARTIC_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"MOVING_QUARTIC_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"MOVING_QUARTIC_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"MOVING_QUARTIC_AXIOMS {state.axioms.toList}"
  logInfo m!"MOVING_QUARTIC_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"MOVING_QUARTIC_TOTAL_DECLARATIONS {selected.size}"
  logInfo "MOVING_QUARTIC_KERNEL_PASSED"
