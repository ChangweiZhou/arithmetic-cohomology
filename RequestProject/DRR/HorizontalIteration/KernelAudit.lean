import RequestProject.DRR.HorizontalIteration
import RequestProject.DRR.Noether

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive kernel and transitive-dependency audit of all eight implementation
modules. Includes private and generated declarations. It does not discharge
the explicitly supplied Mumford normalization or metric comparisons. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_HORIZONTAL_NOETHER_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.DRR.HorizontalIteration.Geometry,
    `RequestProject.DRR.HorizontalIteration.Iteration,
    `RequestProject.DRR.HorizontalIteration.Serre,
    `RequestProject.DRR.HorizontalIteration.TensorCancellation,
    `RequestProject.DRR.HorizontalIteration.RelativeRR,
    `RequestProject.DRR.HorizontalIteration.AbsoluteReduction,
    `RequestProject.DRR.Noether.Boundary,
    `RequestProject.DRR.Noether.Comparison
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
            throwError m!"DRR_HORIZONTAL_NOETHER_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_HORIZONTAL_NOETHER_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"DRR_HORIZONTAL_NOETHER_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_HORIZONTAL_NOETHER_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_HORIZONTAL_NOETHER_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_HORIZONTAL_NOETHER_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_HORIZONTAL_NOETHER_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"DRR_HORIZONTAL_NOETHER_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_HORIZONTAL_NOETHER_KERNEL_PASSED"

#check ArithCoh.DRR.HorizontalIteration.relativeRR_up
#check ArithCoh.DRR.HorizontalIteration.relativeRR_down
#check ArithCoh.DRR.HorizontalIteration.horizontal_adjunction
#check ArithCoh.DRR.HorizontalIteration.curveLambda_arithmeticSerre
#check ArithCoh.DRR.HorizontalIteration.absoluteRR_up_of_mumford
#check ArithCoh.DRR.Noether.cotangentCorrection_degree
#check ArithCoh.DRR.Noether.boundaryCorrection_degree
#check ArithCoh.DRR.Noether.noether_degree_ledger
#check ArithCoh.DRR.Noether.noether_degree_of_integral_isometry
