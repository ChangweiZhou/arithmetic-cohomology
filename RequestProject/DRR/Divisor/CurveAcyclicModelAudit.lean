import RequestProject.DRR.AcyclicModel
import RequestProject.DRR.Divisor.CurveAcyclicModel

open Lean Elab Command
set_option maxHeartbeats 0

/-! Audit every public/private/generated declaration of the actual acyclic
concentration and curve-model comparison. This certifies normalized integral
model comparison and S6 insertion at the explicit H1-acyclic scope, not full DRR. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_ACYCLIC_MODEL_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.DRR.AcyclicModel,
    `RequestProject.DRR.Divisor.CurveAcyclicModel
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
            throwError m!"DRR_ACYCLIC_MODEL_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_ACYCLIC_MODEL_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_ACYCLIC_MODEL_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_ACYCLIC_MODEL_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_ACYCLIC_MODEL_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_ACYCLIC_MODEL_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_ACYCLIC_MODEL_TOTAL_MODULES {modules.size}"
  logInfo m!"DRR_ACYCLIC_MODEL_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_ACYCLIC_MODEL_KERNEL_PASSED"

#check ArithCoh.DRR.AcyclicModel.surjective_of_H1_subsingleton
#check ArithCoh.DRR.AcyclicModel.kernel_projective
#check ArithCoh.DRR.AcyclicModel.concentratedModel
#check ArithCoh.DRR.AcyclicModel.zeroDeterminantData
#check ArithCoh.DRR.AcyclicModel.modelToH0
#check ArithCoh.DRR.AcyclicModel.modelToH0_eq_of_comparison
#check ArithCoh.DRR.AcyclicModel.modelToH0_modelChange
#check ArithCoh.DRR.Divisor.curveAcyclicH0_projective
#check ArithCoh.DRR.Divisor.curveModelToH0
#check ArithCoh.DRR.Divisor.curveModelToH0_modelChange
#check ArithCoh.DRR.Divisor.arithmeticLambdaToH0
#check ArithCoh.DRR.Divisor.arithmeticAcyclicInsertion
#check ArithCoh.DRR.Divisor.arithmeticAcyclicInsertion_square
