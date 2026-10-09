import RequestProject.DRR.Divisor.CurveAcyclicInsertionComparison

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive public/private/generated declaration audit of actual integral
actual geometric determinant coordinates and original frontend agreement. The ambient
embedding remains fixed; no Mumford/metric claim is certified. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_ACYCLIC_AGREEMENT_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.DRR.InsertionMaps.AcyclicRowCoordinates,
    `RequestProject.DRR.InsertionMaps.ConcentratedInsertionSquare,
    `RequestProject.DRR.Divisor.CurveAcyclicDeterminantCoordinates,
    `RequestProject.DRR.Divisor.CurveAcyclicInsertionSquare,
    `RequestProject.DRR.Divisor.CurveAcyclicH0Comparison,
    `RequestProject.DRR.Divisor.CurveAcyclicInsertionComparison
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
            throwError m!"DRR_ACYCLIC_AGREEMENT_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_ACYCLIC_AGREEMENT_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_ACYCLIC_AGREEMENT_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_ACYCLIC_AGREEMENT_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_ACYCLIC_AGREEMENT_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_ACYCLIC_AGREEMENT_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_ACYCLIC_AGREEMENT_TOTAL_MODULES {modules.size}"
  logInfo m!"DRR_ACYCLIC_AGREEMENT_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_ACYCLIC_AGREEMENT_KERNEL_PASSED"
