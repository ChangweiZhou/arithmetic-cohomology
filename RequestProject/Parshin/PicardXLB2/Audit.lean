import RequestProject.Parshin.PicardXLB2

open Lean Elab Command
set_option maxHeartbeats 0



run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PARSHIN_XLB2_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.PicardXLB2.Syzygies,
    `RequestProject.Parshin.PicardXLB2.FiniteNormalization,
    `RequestProject.Parshin.PicardXLB2.CoverPresentation,
    `RequestProject.Parshin.PicardXLB2.NormalizationRelations,
    `RequestProject.Parshin.PicardXLB2.Jacobian,
    `RequestProject.Parshin.PicardXLB2.GenericRecovery,
    `RequestProject.Parshin.PicardXLB2.Overlap,
    `RequestProject.Parshin.PicardXLB2.NormalizationLift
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
            throwError m!"PARSHIN_XLB2_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"PARSHIN_XLB2_EMPTY_MODULE {modules[i]!}"
    logInfo m!"PARSHIN_XLB2_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PARSHIN_XLB2_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PARSHIN_XLB2_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PARSHIN_XLB2_AXIOMS {state.axioms.toList}"
  logInfo m!"PARSHIN_XLB2_TOTAL_DECLARATIONS {selected.size}"
  logInfo "PARSHIN_XLB2_KERNEL_PASSED"
