import RequestProject.Mumford.FiniteTensorCohomology
import RequestProject.Mumford.SurfaceAcyclicConeDeterminant
import RequestProject.Mumford.SurfaceConeHomotopy
import RequestProject.Mumford.SurfaceGeometricModelComparison
import RequestProject.Mumford.SurfaceGeometricDeterminantTransport
import RequestProject.Mumford.KProjectiveCocycleLift
import RequestProject.Mumford.SymmetricSquareIntegralDiagonal
import RequestProject.Mumford.SymmetricSquareIntegralTransitions

open Lean Elab Command
set_option maxHeartbeats 0



run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_MUMFORD_COHERENCE_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Mumford.FiniteTensorCohomology,
    `RequestProject.Mumford.SurfaceAcyclicConeDeterminant,
    `RequestProject.Mumford.SurfaceConeHomotopy,
    `RequestProject.Mumford.SurfaceGeometricModelComparison,
    `RequestProject.Mumford.SurfaceGeometricDeterminantTransport,
    `RequestProject.Mumford.KProjectiveCocycleLift,
    `RequestProject.Mumford.SymmetricSquareIntegralDiagonal,
    `RequestProject.Mumford.SymmetricSquareIntegralTransitions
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
            throwError m!"DRR_MUMFORD_COHERENCE_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_MUMFORD_COHERENCE_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_MUMFORD_COHERENCE_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_MUMFORD_COHERENCE_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_MUMFORD_COHERENCE_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_MUMFORD_COHERENCE_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_MUMFORD_COHERENCE_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_MUMFORD_COHERENCE_KERNEL_PASSED"
