import RequestProject.Archimedean.ChartClosedGraphRellich
import RequestProject.Archimedean.ChartCutoffEnergy
open Lean Elab Command
set_option maxHeartbeats 0

#check @ArithCoh.Archimedean.chartDbar_closable
#check @ArithCoh.Archimedean.chartDbarClosedOperator_isClosed
#check @ArithCoh.Archimedean.chartDbarClosedOperator_denseDomain
#check @ArithCoh.Archimedean.chartDbarClosedOperator_onTest
#check @ArithCoh.Archimedean.chartDbarGraphInput_injective
#check @ArithCoh.Archimedean.isCompact_closure_closedGraph_input
#check @ArithCoh.Archimedean.exists_chartTestCutoff_energy_bound
#check @ArithCoh.Archimedean.isCompact_closure_chartTestCutoff

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_CHART_GRAPH_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Archimedean.ChartCutoffEnergy,
    `RequestProject.Archimedean.ChartDbarClosure,
    `RequestProject.Archimedean.ChartClosedGraphRellich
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
            throwError m!"DRR_CHART_GRAPH_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_CHART_GRAPH_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_CHART_GRAPH_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_CHART_GRAPH_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_CHART_GRAPH_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_CHART_GRAPH_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_CHART_GRAPH_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_CHART_GRAPH_KERNEL_PASSED"
