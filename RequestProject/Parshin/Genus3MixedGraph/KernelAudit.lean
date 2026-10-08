import RequestProject.Parshin.Genus3MixedGraph

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive kernel and transitive dependency audit for every declaration
in this iteration. All electrical calculations use constructed networks and solved unit currents.
Continuous graph interpretation, actual geometric cover and analytic realization
remain explicit foundations; no global arithmetic BMY inequality is proved. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "GENUS3_MIXED_GRAPH_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.Parshin.Genus3MixedGraph.AnalyticLedger,
    `RequestProject.Parshin.Genus3MixedGraph.Base,
    `RequestProject.Parshin.Genus3MixedGraph.CharacterBoundary,
    `RequestProject.Parshin.Genus3MixedGraph.CharacterDimension,
    `RequestProject.Parshin.Genus3MixedGraph.CharacterEmbedding,
    `RequestProject.Parshin.Genus3MixedGraph.CharacterRanks,
    `RequestProject.Parshin.Genus3MixedGraph.Contractions,
    `RequestProject.Parshin.Genus3MixedGraph.GreenCoordinates,
    `RequestProject.Parshin.Genus3MixedGraph.GreenSolver,
    `RequestProject.Parshin.Genus3MixedGraph.Ledger,
    `RequestProject.Parshin.Genus3MixedGraph.Network,
    `RequestProject.Parshin.Genus3MixedGraph.Results,
    `RequestProject.Parshin.Genus3MixedGraph.SharpBound,
    `RequestProject.Parshin.Genus3MixedGraph.SpectralDecomposition,
    `RequestProject.Parshin.Genus3MixedGraph.SpectralDimensions,
    `RequestProject.Parshin.Genus3MixedGraph.Spectrum,
    `RequestProject.Parshin.Genus3MixedGraph.Tau,
    `RequestProject.Parshin.Genus3MixedGraph.Theta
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
            throwError m!"GENUS3_MIXED_GRAPH_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"GENUS3_MIXED_GRAPH_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"GENUS3_MIXED_GRAPH_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"GENUS3_MIXED_GRAPH_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"GENUS3_MIXED_GRAPH_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"GENUS3_MIXED_GRAPH_AXIOMS {state.axioms.toList}"
  logInfo m!"GENUS3_MIXED_GRAPH_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"GENUS3_MIXED_GRAPH_TOTAL_DECLARATIONS {selected.size}"
  logInfo "GENUS3_MIXED_GRAPH_KERNEL_PASSED"

#print axioms ArithCoh.Parshin.Genus3MixedGraph.green_poisson
#print axioms ArithCoh.Parshin.Genus3MixedGraph.defect_uniform_bound_iff
#print axioms ArithCoh.Parshin.Genus3MixedGraph.actualSectorCycles_finrank
#print axioms ArithCoh.Parshin.Genus3MixedGraph.full_corrected_cost_profile
#print axioms ArithCoh.Parshin.Genus3MixedGraph.graph_negativity_does_not_force_packet_nonpositive
