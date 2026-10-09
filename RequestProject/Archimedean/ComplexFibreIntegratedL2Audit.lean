import RequestProject.Archimedean.ComplexFibreLineL2Completion
open Lean Elab Command
set_option maxHeartbeats 0

#check @ArithCoh.Archimedean.complexFibreSupportedScalarEnergyDensity_integrable
#check @ArithCoh.Archimedean.complexFibreSupportedDbarEnergyDensity_integrable
#check @ArithCoh.Archimedean.complexFibreIntegratedScalarEnergy_eq_zero_iff
#check @ArithCoh.Archimedean.complexFibreIntegratedScalarEnergy_smul
#check @ArithCoh.Archimedean.complexFibreIntegratedLineInnerProductCore
#check @ArithCoh.Archimedean.complexFibreLineL2Embedding_norm_sq
#check @ArithCoh.Archimedean.complexFibreLineL2Embedding_denseRange
#check @ArithCoh.Archimedean.complexFibreLineL2CompleteSpace

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_INTEGRATED_L2_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Archimedean.ComplexFibreIntegratedLineEnergy,
    `RequestProject.Archimedean.ComplexFibreLineEnergyDefinite,
    `RequestProject.Archimedean.ComplexFibreIntegratedLinePairing,
    `RequestProject.Archimedean.ComplexFibreLineL2Completion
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
            throwError m!"DRR_INTEGRATED_L2_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_INTEGRATED_L2_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_INTEGRATED_L2_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_INTEGRATED_L2_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_INTEGRATED_L2_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_INTEGRATED_L2_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_INTEGRATED_L2_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_INTEGRATED_L2_KERNEL_PASSED"
