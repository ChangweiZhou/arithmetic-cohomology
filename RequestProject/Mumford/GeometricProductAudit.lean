import RequestProject.Mumford.TensorTotalQuasiIso
import RequestProject.Mumford.TensorTotalLeftQuasiIso
import RequestProject.Mumford.AtlasFiniteTensor
import RequestProject.Mumford.ExternalTensorOpenIso
import RequestProject.Mumford.ProductCechComparison
import RequestProject.Mumford.ProductCechTermIso
import RequestProject.Mumford.ProductCechGeometry
import RequestProject.Mumford.NatBicomplexCoordinates
import RequestProject.Mumford.DoubleCechFreeResolution
import RequestProject.Mumford.PlaneDiagonalConormalBaseChange
import RequestProject.Mumford.PlaneDiagonalConormalSwap

open Lean Elab Command
set_option maxHeartbeats 0



run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_MUMFORD_PRODUCT_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Mumford.TensorTotalQuasiIso,
    `RequestProject.Mumford.TensorTotalLeftQuasiIso,
    `RequestProject.Mumford.AtlasFiniteTensor,
    `RequestProject.Mumford.ExternalTensorOpenIso,
    `RequestProject.Mumford.ProductCechComparison,
    `RequestProject.Mumford.ProductCechTermIso,
    `RequestProject.Mumford.ProductCechGeometry,
    `RequestProject.Mumford.NatBicomplexCoordinates,
    `RequestProject.Mumford.DoubleCechFreeResolution,
    `RequestProject.Mumford.PlaneDiagonalConormalBaseChange,
    `RequestProject.Mumford.PlaneDiagonalConormalSwap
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
            throwError m!"DRR_MUMFORD_PRODUCT_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_MUMFORD_PRODUCT_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_MUMFORD_PRODUCT_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_MUMFORD_PRODUCT_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_MUMFORD_PRODUCT_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_MUMFORD_PRODUCT_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_MUMFORD_PRODUCT_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_MUMFORD_PRODUCT_KERNEL_PASSED"
