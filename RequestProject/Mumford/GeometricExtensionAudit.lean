import RequestProject.Mumford.GeometricExtensionCocycle
import RequestProject.Mumford.TwistedExtensionCochain
import RequestProject.Mumford.GeometricExtensionQuasiIso
import RequestProject.Mumford.GeometricExtensionComparison
import RequestProject.Mumford.FourTermDeterminantCoordinates
import RequestProject.Mumford.SurfaceConeDeterminantHomotopy
import RequestProject.Mumford.ProductFactorSwapGeometry
import RequestProject.Mumford.SymmetricSquareIntegralSheaf
import RequestProject.Mumford.SymmetricSquareIntegralCocycle

open Lean Elab Command
set_option maxHeartbeats 0



run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_MUMFORD_EXTENSION_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Mumford.GeometricExtensionCocycle,
    `RequestProject.Mumford.TwistedExtensionCochain,
    `RequestProject.Mumford.GeometricExtensionQuasiIso,
    `RequestProject.Mumford.GeometricExtensionComparison,
    `RequestProject.Mumford.FourTermDeterminantCoordinates,
    `RequestProject.Mumford.SurfaceConeDeterminantHomotopy,
    `RequestProject.Mumford.ProductFactorSwapGeometry,
    `RequestProject.Mumford.SymmetricSquareIntegralSheaf,
    `RequestProject.Mumford.SymmetricSquareIntegralCocycle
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
            throwError m!"DRR_MUMFORD_EXTENSION_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_MUMFORD_EXTENSION_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_MUMFORD_EXTENSION_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_MUMFORD_EXTENSION_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_MUMFORD_EXTENSION_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_MUMFORD_EXTENSION_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_MUMFORD_EXTENSION_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_MUMFORD_EXTENSION_KERNEL_PASSED"
