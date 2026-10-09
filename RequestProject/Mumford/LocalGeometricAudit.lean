import RequestProject.Mumford.CartierPowerFrame
import RequestProject.Mumford.CurveTensorComplex
import RequestProject.Mumford.CurveTensorCochain
import RequestProject.Mumford.DiagonalPowerRows
import RequestProject.Mumford.FiniteNormSquare
import RequestProject.Mumford.PlaneSmoothResidue
import RequestProject.Mumford.TensorEigenspaceBasis

open Lean Elab Command
set_option maxHeartbeats 0

#check @ArithCoh.Mumford.diagonalCotangentSwapLinear_eq_neg
#check @ArithCoh.Mumford.diagonalGradedSwap_eq_sign
#check @ArithCoh.Mumford.diagonalMinusIdealEquiv
#check @ArithCoh.Mumford.cartierPowerLayerFrame
#check @ArithCoh.Mumford.cartierPowerFrame_unit_change
#check @ArithCoh.Mumford.CurveTensorComplex.differential_squared
#check @ArithCoh.Mumford.EquivariantTensor.mixedTensorDeterminantTrivialization
#check @ArithCoh.Mumford.FiniteNormSquare.finiteNormSquareCanonical
#check @ArithCoh.Mumford.FiniteNormSquare.finiteNormSquareCanonical_natural

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_MUMFORD_LOCAL_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Mumford.CartierPowerFrame,
    `RequestProject.Mumford.CurveTensorComplex,
    `RequestProject.Mumford.CurveTensorCochain,
    `RequestProject.Mumford.DiagonalCotangent,
    `RequestProject.Mumford.DiagonalPowerRows,
    `RequestProject.Mumford.DiagonalPowers,
    `RequestProject.Mumford.EquivariantTensor,
    `RequestProject.Mumford.FiniteNormSquare,
    `RequestProject.Mumford.InvolutionSplit,
    `RequestProject.Mumford.PlaneSmoothResidue,
    `RequestProject.Mumford.TensorEigenspaceBasis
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
            throwError m!"DRR_MUMFORD_LOCAL_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_MUMFORD_LOCAL_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_MUMFORD_LOCAL_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_MUMFORD_LOCAL_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_MUMFORD_LOCAL_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_MUMFORD_LOCAL_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_MUMFORD_LOCAL_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_MUMFORD_LOCAL_KERNEL_PASSED"
