import RequestProject.DRR.HorizontalCube
import RequestProject.DRR.ComplexComparison

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive audit of the signed horizontal CUBE and finite complex comparison
packages. Every public/private/generated declaration is required to be kernel
checked, with only the standard foundational axioms transitively. This does not
discharge the explicit presentation, Mumford, or metric-realization obligations. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_CUBE_COMPLEX_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.DRR.HorizontalCube.Tensor,
    `RequestProject.DRR.HorizontalCube.CrossEffect,
    `RequestProject.DRR.HorizontalCube.Word,
    `RequestProject.DRR.HorizontalCube.RelativeRR,
    `RequestProject.DRR.ComplexComparison.BaseChange,
    `RequestProject.DRR.ComplexComparison.FiniteCone,
    `RequestProject.DRR.ComplexComparison.Hermitian,
    `RequestProject.DRR.ComplexComparison.ExteriorComparison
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
            throwError m!"DRR_CUBE_COMPLEX_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_CUBE_COMPLEX_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"DRR_CUBE_COMPLEX_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_CUBE_COMPLEX_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_CUBE_COMPLEX_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_CUBE_COMPLEX_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_CUBE_COMPLEX_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"DRR_CUBE_COMPLEX_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_CUBE_COMPLEX_KERNEL_PASSED"

#check ArithCoh.DRR.HorizontalCube.word_cube
#check ArithCoh.DRR.HorizontalCube.wordCost_congr
#check ArithCoh.DRR.HorizontalCube.relativeRR_of_horizontalPresentation
#check ArithCoh.DRR.HorizontalCube.relativeRR_word_background
#check ArithCoh.DRR.HorizontalCube.absoluteRR_of_horizontalPresentation_of_mumford
#check ArithCoh.DRR.ComplexComparison.extensionCoordinateIso
#check ArithCoh.DRR.ComplexComparison.integral_transport_eq_finite_cone
#check ArithCoh.DRR.ComplexComparison.finiteHermitianNorm_log_formula
#check ArithCoh.DRR.ComplexComparison.integral_transport_hermitian_norm
#check ArithCoh.DRR.ComplexComparison.integral_transport_to_exterior
#check ArithCoh.DRR.ComplexComparison.cohomology_transport_norm
#check ArithCoh.DRR.ComplexComparison.cohomology_coordinate_transport_norm
