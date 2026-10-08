import RequestProject.Parshin.PrymCommonCover

open Lean Elab Command
set_option maxHeartbeats 0

/-! Every declaration in the eleven common-cover implementation modules,
including private and generated declarations, must be present in the
kernel's checked environment. The audit also traverses all transitive
axiom dependencies. It does not discharge the explicit geometric,
analytic or continuous-approximation hypotheses of these declarations. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "COMMON_COVER_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.Parshin.PrymCommonCover.PacketClass,
    `RequestProject.Parshin.PrymCommonCover.Characters,
    `RequestProject.Parshin.PrymCommonCover.CharactersDeterminant,
    `RequestProject.Parshin.PrymCommonCover.CharactersLattice,
    `RequestProject.Parshin.PrymCommonCover.MetricNormalization,
    `RequestProject.Parshin.PrymCommonCover.GraphEnergy,
    `RequestProject.Parshin.PrymCommonCover.GraphCover,
    `RequestProject.Parshin.PrymCommonCover.EnergyLimits,
    `RequestProject.Parshin.PrymCommonCover.IntervalEnergy,
    `RequestProject.Parshin.PrymCommonCover.BoundaryGraphs,
    `RequestProject.Parshin.PrymCommonCover.Analytic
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
            throwError m!"COMMON_COVER_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"COMMON_COVER_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"COMMON_COVER_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"COMMON_COVER_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"COMMON_COVER_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"COMMON_COVER_AXIOMS {state.axioms.toList}"
  logInfo m!"COMMON_COVER_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"COMMON_COVER_TOTAL_DECLARATIONS {selected.size}"
  logInfo "COMMON_COVER_KERNEL_PASSED"
