import RequestProject.Archimedean.ComplexFibreLineEnergyChangeVariables
open Lean Elab Command
set_option maxHeartbeats 0

#check @ArithCoh.Archimedean.complexFibreFrameTransition_deriv_inverse_product
#check @ArithCoh.Archimedean.complexFibreFrameTransition_real_jacobian
#check @ArithCoh.Archimedean.complexFibreFrameTransition_integrable_image_iff
#check @ArithCoh.Archimedean.complexFibreSmoothAreaDensity
#check @ArithCoh.Archimedean.complexFibreLineScalarEnergy_integral_change_chart
#check @ArithCoh.Archimedean.complexFibreLineDbarEnergy_integral_change_chart

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_CHART_MEASURE_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Archimedean.ComplexFibreFrameCoordinateDerivatives,
    `RequestProject.Archimedean.ComplexFibreSmoothAreaDensity,
    `RequestProject.Archimedean.ComplexFibreChartJacobian,
    `RequestProject.Archimedean.ComplexFibreLineEnergyChangeVariables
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
            throwError m!"DRR_CHART_MEASURE_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_CHART_MEASURE_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_CHART_MEASURE_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_CHART_MEASURE_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_CHART_MEASURE_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_CHART_MEASURE_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_CHART_MEASURE_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_CHART_MEASURE_KERNEL_PASSED"
