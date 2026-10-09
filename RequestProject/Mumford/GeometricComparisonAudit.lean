import RequestProject.Mumford.PlaneAdjunctionBaseChange
import RequestProject.Mumford.ProductAffineCharts
import RequestProject.Mumford.ExternalTensorSections
import RequestProject.Mumford.CurveTensorFunctor
import RequestProject.Mumford.CurveTensorInvariantHomotopy
import RequestProject.Mumford.PlaneDiagonalCartier
import RequestProject.Mumford.PlaneDiagonalCoordinates
import RequestProject.Mumford.PlaneDiagonalLocalModel
import RequestProject.Mumford.CechTensorTotal
import RequestProject.Mumford.PlaneDiagonalDerivativeChart
import RequestProject.Mumford.ExternalTensorBalanced
import RequestProject.Mumford.FlatTensorRows

open Lean Elab Command
set_option maxHeartbeats 0

#check @ArithCoh.Mumford.PlaneAdjunctionBaseChange.adjunction_baseChange
#check @ArithCoh.Mumford.ProductAffineCharts.chartTensorIso
#check @ArithCoh.Mumford.ExternalTensorSections.externalSection_res
#check @ArithCoh.Mumford.ExternalTensorSections.externalSection_source_res
#check @ArithCoh.Mumford.CurveTensorInvariantHomotopy.plusTensorHomotopyEquiv
#check @ArithCoh.Mumford.CurveTensorInvariantHomotopy.minusTensorHomotopyEquiv
#check @ArithCoh.Mumford.PlaneDiagonalCartier.planeDiagonalEquation_regular
#check @ArithCoh.Mumford.PlaneDiagonalCoordinates.productCoordinates
#check @ArithCoh.Mumford.PlaneDiagonalLocalModel.restriction_dividedDifference
#check @ArithCoh.Mumford.CechTensorTotal.tensorTotalMap_summand

#check @ArithCoh.Mumford.PlaneDiagonalDerivativeChart.localizedDiagonal_kernel
#check @ArithCoh.Mumford.ExternalTensorBalanced.externalTensorMap_source_res
#check @ArithCoh.Mumford.FlatTensorRows.atlasTensorRowMap_quasiIso

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_MUMFORD_COMPARISON_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Mumford.PlaneAdjunctionBaseChange,
    `RequestProject.Mumford.ProductAffineCharts,
    `RequestProject.Mumford.ExternalTensorSections,
    `RequestProject.Mumford.CurveTensorFunctor,
    `RequestProject.Mumford.CurveTensorInvariantHomotopy,
    `RequestProject.Mumford.PlaneDiagonalCartier,
    `RequestProject.Mumford.PlaneDiagonalCoordinates,
    `RequestProject.Mumford.PlaneDiagonalLocalModel,
    `RequestProject.Mumford.CechTensorTotal,
    `RequestProject.Mumford.PlaneDiagonalDerivativeChart,
    `RequestProject.Mumford.ExternalTensorBalanced,
    `RequestProject.Mumford.FlatTensorRows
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
            throwError m!"DRR_MUMFORD_COMPARISON_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_MUMFORD_COMPARISON_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_MUMFORD_COMPARISON_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_MUMFORD_COMPARISON_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_MUMFORD_COMPARISON_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_MUMFORD_COMPARISON_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_MUMFORD_COMPARISON_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_MUMFORD_COMPARISON_KERNEL_PASSED"
