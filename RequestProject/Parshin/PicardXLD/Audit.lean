import RequestProject.Parshin.PicardXLD

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive declaration and recursive axiom audit of Picard XLD. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PICARD_XLD_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.PicardXLD.MainNormalization,
    `RequestProject.Parshin.PicardXLD.MainCoverBasis,
    `RequestProject.Parshin.PicardXLD.GenericMain,
    `RequestProject.Parshin.PicardXLD.TailJacobian,
    `RequestProject.Parshin.PicardXLD.TailScaling,
    `RequestProject.Parshin.PicardXLD.MainCoverEquations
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
            throwError m!"PICARD_XLD_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"PICARD_XLD_EMPTY_MODULE {modules[i]!}"
    logInfo m!"PICARD_XLD_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PICARD_XLD_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PICARD_XLD_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PICARD_XLD_AXIOMS {state.axioms.toList}"
  logInfo m!"PICARD_XLD_TOTAL_MODULES {modules.size}"
  logInfo m!"PICARD_XLD_TOTAL_DECLARATIONS {selected.size}"
  logInfo "PICARD_XLD_KERNEL_PASSED"
