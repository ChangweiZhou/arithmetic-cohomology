import RequestProject.Mumford.CurveTensorDeterminant
import RequestProject.Mumford.TensorDeterminantNaturality

open Lean Elab Command
set_option maxHeartbeats 0

#check @ArithCoh.Mumford.CurveTensorDeterminant.curveTensorDeterminantEquiv
#check @ArithCoh.Mumford.CurveTensorDeterminant.curveTensorDeterminantEquiv_basis_independent
#check @ArithCoh.Mumford.CurveTensorDeterminant.curveTensorDeterminantEquiv_component_tensors
#check @ArithCoh.Mumford.TensorDeterminantCharacter.tensorDeterminantRatioEquiv_natural

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_MUMFORD_FINITE_TENSOR_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Mumford.CurveTensorDeterminant,
    `RequestProject.Mumford.TensorDeterminantNaturality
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
            throwError m!"DRR_MUMFORD_FINITE_TENSOR_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_MUMFORD_FINITE_TENSOR_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_MUMFORD_FINITE_TENSOR_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_MUMFORD_FINITE_TENSOR_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_MUMFORD_FINITE_TENSOR_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_MUMFORD_FINITE_TENSOR_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_MUMFORD_FINITE_TENSOR_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_MUMFORD_FINITE_TENSOR_KERNEL_PASSED"
