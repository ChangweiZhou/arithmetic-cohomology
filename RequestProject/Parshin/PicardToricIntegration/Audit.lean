import RequestProject.Parshin.PicardToricIntegration

open Lean Elab Command
set_option maxHeartbeats 0



run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PARSHIN_PICARD_TORIC_INTEGRATION_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.PicardToricIntegration.ToricPresentation,
    `RequestProject.Parshin.PicardToricIntegration.OldChartEquiv,
    `RequestProject.Parshin.PicardToricIntegration.KummerUnit,
    `RequestProject.Parshin.PicardToricIntegration.NodeDualizing,
    `RequestProject.Parshin.PicardToricIntegration.SeriesDecomposition,
    `RequestProject.Parshin.PicardToricIntegration.CompletedChart,
    `RequestProject.Parshin.PicardToricIntegration.AffineChart,
    `RequestProject.Parshin.PicardToricIntegration.LocalCharts,
    `RequestProject.Parshin.PicardToricIntegration.SectionBudget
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
            throwError m!"PARSHIN_PICARD_TORIC_INTEGRATION_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"PARSHIN_PICARD_TORIC_INTEGRATION_EMPTY_MODULE {modules[i]!}"
    logInfo m!"PARSHIN_PICARD_TORIC_INTEGRATION_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PARSHIN_PICARD_TORIC_INTEGRATION_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PARSHIN_PICARD_TORIC_INTEGRATION_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PARSHIN_PICARD_TORIC_INTEGRATION_AXIOMS {state.axioms.toList}"
  logInfo m!"PARSHIN_PICARD_TORIC_INTEGRATION_TOTAL_DECLARATIONS {selected.size}"
  logInfo "PARSHIN_PICARD_TORIC_INTEGRATION_KERNEL_PASSED"
