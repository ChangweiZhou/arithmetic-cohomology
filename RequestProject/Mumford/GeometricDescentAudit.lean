import RequestProject.Mumford.PlaneAdjunctionWedge
import RequestProject.Mumford.PlaneResidueBaseChange
import RequestProject.Mumford.PlaneUnimodularResidue
import RequestProject.Mumford.PlaneSmoothJacobian
import RequestProject.Mumford.PlaneSmoothAdjunction
import RequestProject.Mumford.PlaneSmoothNormalization
import RequestProject.Mumford.SurfaceCartierIntersection
import RequestProject.Mumford.SurfaceCartierPoint
import RequestProject.Mumford.SymmetricSquareAntiLine
import RequestProject.Mumford.SymmetricSquareAffineCover

open Lean Elab Command
set_option maxHeartbeats 0

#check @ArithCoh.Mumford.PlaneAdjunctionWedge.adjunction_unique
#check @ArithCoh.Mumford.PlaneResidueBaseChange.chartResidueMap_baseChange
#check @ArithCoh.Mumford.PlaneUnimodularResidue.residueEquiv
#check @ArithCoh.Mumford.PlaneSmoothJacobian.existsJacobianBezout
#check @ArithCoh.Mumford.PlaneSmoothAdjunction.adjunctionSheafIso
#check @ArithCoh.Mumford.PlaneSmoothNormalization.adjunction_unique
#check @ArithCoh.Mumford.PlaneSmoothNormalization.equationAdjunction_independent
#check @ArithCoh.Mumford.SurfaceCartierIntersection.secondSheafRow_shortExact
#check @ArithCoh.Mumford.SurfaceCartierPoint.intersection_finite
#check @ArithCoh.Mumford.SymmetricSquareAntiLine.eigenVectors_determinant
#check @ArithCoh.Mumford.SymmetricSquareAntiLine.antiGenerator_square
#check @ArithCoh.Mumford.SymmetricSquareAffineCover.affineCover_flat_and_surjective
#check @ArithCoh.Mumford.SymmetricSquareAffineCover.algebraNorm_eq_quadraticNorm
#check @ArithCoh.Mumford.SymmetricSquareAffineCover.tracePairing_determinant

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_MUMFORD_DESCENT_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Mumford.PlaneAdjunctionWedge,
    `RequestProject.Mumford.PlaneResidueBaseChange,
    `RequestProject.Mumford.PlaneUnimodularResidue,
    `RequestProject.Mumford.PlaneSmoothJacobian,
    `RequestProject.Mumford.PlaneSmoothAdjunction,
    `RequestProject.Mumford.PlaneSmoothNormalization,
    `RequestProject.Mumford.SurfaceCartierIntersection,
    `RequestProject.Mumford.SurfaceCartierPoint,
    `RequestProject.Mumford.SymmetricSquareAntiLine,
    `RequestProject.Mumford.SymmetricSquareAffineCover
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
            throwError m!"DRR_MUMFORD_DESCENT_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_MUMFORD_DESCENT_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_MUMFORD_DESCENT_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_MUMFORD_DESCENT_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_MUMFORD_DESCENT_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_MUMFORD_DESCENT_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_MUMFORD_DESCENT_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_MUMFORD_DESCENT_KERNEL_PASSED"
