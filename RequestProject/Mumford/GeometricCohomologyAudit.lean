import RequestProject.Mumford.SheafTensorSymmetry
import RequestProject.Mumford.ProductCechSwap
import RequestProject.Mumford.DoubleCechInjectiveRows
import RequestProject.Mumford.DoubleCechBottomExact
import RequestProject.Mumford.DoubleCechInjectiveTotal
import RequestProject.Mumford.DoubleCechExtComparison
import RequestProject.Mumford.NatBicomplexDifferentialCoordinates
import RequestProject.Mumford.DoubleCechFreeDifferential
import RequestProject.Mumford.ProductDoubleFreeDifferential
import RequestProject.Mumford.ProductDoubleCohomology
import RequestProject.Mumford.SurfaceProjectiveComparison
import RequestProject.Mumford.SurfaceThreeTermComparison
import RequestProject.Mumford.AtlasTensorDeterminantModel
import RequestProject.Mumford.SymmetricSquareIntegralQuotient

open Lean Elab Command
set_option maxHeartbeats 0



run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_MUMFORD_COHOMOLOGY_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Mumford.SheafTensorSymmetry,
    `RequestProject.Mumford.ProductCechSwap,
    `RequestProject.Mumford.DoubleCechInjectiveRows,
    `RequestProject.Mumford.DoubleCechBottomExact,
    `RequestProject.Mumford.DoubleCechInjectiveTotal,
    `RequestProject.Mumford.DoubleCechExtComparison,
    `RequestProject.Mumford.NatBicomplexDifferentialCoordinates,
    `RequestProject.Mumford.DoubleCechFreeDifferential,
    `RequestProject.Mumford.ProductDoubleFreeDifferential,
    `RequestProject.Mumford.ProductDoubleCohomology,
    `RequestProject.Mumford.SurfaceProjectiveComparison,
    `RequestProject.Mumford.SurfaceThreeTermComparison,
    `RequestProject.Mumford.AtlasTensorDeterminantModel,
    `RequestProject.Mumford.SymmetricSquareIntegralQuotient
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
            throwError m!"DRR_MUMFORD_COHOMOLOGY_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_MUMFORD_COHOMOLOGY_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_MUMFORD_COHOMOLOGY_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_MUMFORD_COHOMOLOGY_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_MUMFORD_COHOMOLOGY_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_MUMFORD_COHOMOLOGY_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_MUMFORD_COHOMOLOGY_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_MUMFORD_COHOMOLOGY_KERNEL_PASSED"
