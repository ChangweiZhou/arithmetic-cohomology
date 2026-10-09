import RequestProject.Archimedean.ComplexFibreOriginalPatchEnergy
open Lean Elab Command
set_option maxHeartbeats 0

#check @ArithCoh.Archimedean.complexFibrePartitionCoefficientTest_dbar_split
#check @ArithCoh.Archimedean.exists_complexFibrePartitionDbarError_energy_bound
#check @ArithCoh.Archimedean.exists_complexFibrePartition_localGarding_bound
#check @ArithCoh.Archimedean.complexFibreOriginalPatchDbarNormSq_eq_representative
#check @ArithCoh.Archimedean.complexFibre_constructedFiniteL2_rellich

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_LINE_DBAR_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Archimedean.ComplexFibrePartitionDbar,
    `RequestProject.Archimedean.ComplexFibrePartitionEnergy,
    `RequestProject.Archimedean.ComplexFibreOriginalPatchEnergy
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
            throwError m!"DRR_LINE_DBAR_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_LINE_DBAR_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_LINE_DBAR_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_LINE_DBAR_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_LINE_DBAR_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_LINE_DBAR_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_LINE_DBAR_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_LINE_DBAR_KERNEL_PASSED"
