import RequestProject.Mumford.AffineDiagonalGeometry
import RequestProject.Mumford.AffineLineDiagonal
import RequestProject.Mumford.AffineLineProductCoordinates
import RequestProject.Mumford.PrincipalConormalFrame
import RequestProject.Mumford.PlaneAdjunctionIsomorphism
import RequestProject.Mumford.PlaneChartAdjunction
import RequestProject.Mumford.SurfaceCartierRestriction
import RequestProject.Mumford.SymmetricSquareChart
import RequestProject.Mumford.TensorDeterminantCharacter

open Lean Elab Command
set_option maxHeartbeats 0

#check @ArithCoh.Mumford.affineDiagonalSectionMap_kernel
#check @ArithCoh.Mumford.affineProductSwapCoordinates_eq_symmetry
#check @ArithCoh.Mumford.AffineLineProductCoordinates.diagonalIdeal_principal
#check @ArithCoh.Mumford.AffineLineProductCoordinates.diagonalEquation_regular
#check @ArithCoh.Mumford.PrincipalConormalFrame.conormalFrame
#check @ArithCoh.Mumford.PlaneAdjunctionIsomorphism.equationAdjunction_bijective
#check @ArithCoh.Mumford.PlaneChartAdjunction.adjunctionEquiv
#check @ArithCoh.Mumford.SurfaceCartierRestriction.cartierRestrictionRow_shortExact_of_regular
#check @ArithCoh.Mumford.SymmetricSquareChart.chartEquiv
#check @ArithCoh.Mumford.TensorDeterminantCharacter.tensor_determinant_character
#check @ArithCoh.Mumford.TensorDeterminantCharacter.tensorDeterminantRatioEquiv_basis_independent

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_MUMFORD_ASSEMBLY_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Mumford.AffineDiagonalGeometry,
    `RequestProject.Mumford.AffineLineDiagonal,
    `RequestProject.Mumford.AffineLineProductCoordinates,
    `RequestProject.Mumford.PrincipalConormalFrame,
    `RequestProject.Mumford.PlaneAdjunctionIsomorphism,
    `RequestProject.Mumford.PlaneChartAdjunction,
    `RequestProject.Mumford.SurfaceCartierRestriction,
    `RequestProject.Mumford.SymmetricSquareChart,
    `RequestProject.Mumford.TensorDeterminantCharacter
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
            throwError m!"DRR_MUMFORD_ASSEMBLY_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_MUMFORD_ASSEMBLY_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_MUMFORD_ASSEMBLY_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_MUMFORD_ASSEMBLY_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_MUMFORD_ASSEMBLY_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_MUMFORD_ASSEMBLY_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_MUMFORD_ASSEMBLY_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_MUMFORD_ASSEMBLY_KERNEL_PASSED"
