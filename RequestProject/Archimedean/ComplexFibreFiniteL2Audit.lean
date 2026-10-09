import RequestProject.Archimedean.ComplexFibreFiniteLocalizedGraph
open Lean Elab Command
set_option maxHeartbeats 0

#check @ArithCoh.Archimedean.exists_chartWeightedGraph_bounds
#check @ArithCoh.Archimedean.complexFibre_constructedLineMetric_localRellich
#check @ArithCoh.Archimedean.complexFibrePartitionChartWeight_contDiff
#check @ArithCoh.Archimedean.complexFibrePartitionCoefficientTestLinear
#check @ArithCoh.Archimedean.complexFibreFiniteL2Coordinates_injective
#check @ArithCoh.Archimedean.complexFibreFiniteL2Coordinates_rellich
#check @ArithCoh.Archimedean.isClosed_chartL2_supported
#check @ArithCoh.Archimedean.complexFibreFiniteLocalizedGraphInput_injective
#check @ArithCoh.Archimedean.complexFibreFiniteLocalizedGraphInput_isCompactOperator

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_FINITE_L2_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Archimedean.ChartCutoffEnergy,
    `RequestProject.Archimedean.ChartDbarClosure,
    `RequestProject.Archimedean.ChartClosedGraphRellich,
    `RequestProject.Archimedean.ChartMetricEnergy,
    `RequestProject.Archimedean.ChartSupportedCoefficientTest,
    `RequestProject.Archimedean.ChartL2Support,
    `RequestProject.Archimedean.ComplexFibreLineMetricLocalBounds,
    `RequestProject.Archimedean.ComplexFibrePartitionChartSupport,
    `RequestProject.Archimedean.ComplexFibrePartitionCoefficientTest,
    `RequestProject.Archimedean.ComplexFibreFiniteL2Coordinates,
    `RequestProject.Archimedean.ComplexFibreFiniteLocalizedGraph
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
            throwError m!"DRR_FINITE_L2_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_FINITE_L2_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_FINITE_L2_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_FINITE_L2_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_FINITE_L2_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_FINITE_L2_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_FINITE_L2_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_FINITE_L2_KERNEL_PASSED"
