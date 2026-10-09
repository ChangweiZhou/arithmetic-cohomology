import RequestProject.Mumford.NatZTensorComparison
import RequestProject.Mumford.CurveTensorTotalIso
import RequestProject.Mumford.CurveTensorKoszulSwap
import RequestProject.Mumford.AtlasTensorRectangle
import RequestProject.Mumford.DoubleCechFreeChain
import RequestProject.Mumford.DoubleCechAugmented
import RequestProject.Mumford.DoubleCechTotalBoundary
import RequestProject.Mumford.DoubleCechExtAcyclic
import RequestProject.Mumford.ProductDoubleFreeCoordinates
import RequestProject.Mumford.ProductDoubleFreeScalars
import RequestProject.Mumford.SurfaceFiniteModel
import RequestProject.Mumford.SurfaceFiniteCochain
import RequestProject.Mumford.SurfaceFiniteDeterminantModel

open Lean Elab Command
set_option maxHeartbeats 0



run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_MUMFORD_RESOLUTION_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Mumford.NatZTensorComparison,
    `RequestProject.Mumford.CurveTensorTotalIso,
    `RequestProject.Mumford.CurveTensorKoszulSwap,
    `RequestProject.Mumford.AtlasTensorRectangle,
    `RequestProject.Mumford.DoubleCechFreeChain,
    `RequestProject.Mumford.DoubleCechAugmented,
    `RequestProject.Mumford.DoubleCechTotalBoundary,
    `RequestProject.Mumford.DoubleCechExtAcyclic,
    `RequestProject.Mumford.ProductDoubleFreeCoordinates,
    `RequestProject.Mumford.ProductDoubleFreeScalars,
    `RequestProject.Mumford.SurfaceFiniteModel,
    `RequestProject.Mumford.SurfaceFiniteCochain,
    `RequestProject.Mumford.SurfaceFiniteDeterminantModel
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
            throwError m!"DRR_MUMFORD_RESOLUTION_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_MUMFORD_RESOLUTION_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_MUMFORD_RESOLUTION_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_MUMFORD_RESOLUTION_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_MUMFORD_RESOLUTION_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_MUMFORD_RESOLUTION_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_MUMFORD_RESOLUTION_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_MUMFORD_RESOLUTION_KERNEL_PASSED"
