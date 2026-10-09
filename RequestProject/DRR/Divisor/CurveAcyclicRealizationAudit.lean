import RequestProject.DRR.Divisor.CurveAcyclicReduction
import RequestProject.DRR.AcyclicFrameTransport

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive public/private/generated declaration audit of actual integral
actual Čech/H⁰ naturality and acyclic geometric model realization. The ambient
embedding remains fixed; no Mumford/metric claim is certified. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_ACYCLIC_REALIZATION_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.ClosedImmersion.ModuleCohomologyNaturality,
    `RequestProject.SerreLambda.CommonCechH0Naturality,
    `RequestProject.DRR.Divisor.CurveInsertionH0Naturality,
    `RequestProject.DRR.Divisor.CurveAcyclicCycleLift,
    `RequestProject.DRR.AcyclicTermTransport,
    `RequestProject.DRR.AcyclicFrameTransport,
    `RequestProject.DRR.Divisor.CurveAcyclicMiddleComparison,
    `RequestProject.DRR.Divisor.CurveAcyclicReduction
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
            throwError m!"DRR_ACYCLIC_REALIZATION_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_ACYCLIC_REALIZATION_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_ACYCLIC_REALIZATION_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_ACYCLIC_REALIZATION_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_ACYCLIC_REALIZATION_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_ACYCLIC_REALIZATION_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_ACYCLIC_REALIZATION_TOTAL_MODULES {modules.size}"
  logInfo m!"DRR_ACYCLIC_REALIZATION_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_ACYCLIC_REALIZATION_KERNEL_PASSED"
