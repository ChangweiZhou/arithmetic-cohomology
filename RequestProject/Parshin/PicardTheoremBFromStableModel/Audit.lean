import RequestProject.Parshin.PicardTheoremBFromStableModel

open Lean Elab Command
set_option maxHeartbeats 0



run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PARSHIN_PICARD_THEOREM_B_FROM_STABLE_MODEL_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.PicardTheoremBFromStableModel.Orders,
    `RequestProject.Parshin.PicardTheoremBFromStableModel.CompletionDescent,
    `RequestProject.Parshin.PicardTheoremBFromStableModel.SeparatingGluing,
    `RequestProject.Parshin.PicardTheoremBFromStableModel.BasisLift,
    `RequestProject.Parshin.PicardTheoremBFromStableModel.SymmetricProducts,
    `RequestProject.Parshin.PicardTheoremBFromStableModel.PetriMatrix,
    `RequestProject.Parshin.PicardTheoremBFromStableModel.PetriCokernel,
    `RequestProject.Parshin.PicardTheoremBFromStableModel.HodgeWedge,
    `RequestProject.Parshin.PicardTheoremBFromStableModel.PetriFrames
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
            throwError m!"PARSHIN_PICARD_THEOREM_B_FROM_STABLE_MODEL_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"PARSHIN_PICARD_THEOREM_B_FROM_STABLE_MODEL_EMPTY_MODULE {modules[i]!}"
    logInfo m!"PARSHIN_PICARD_THEOREM_B_FROM_STABLE_MODEL_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PARSHIN_PICARD_THEOREM_B_FROM_STABLE_MODEL_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PARSHIN_PICARD_THEOREM_B_FROM_STABLE_MODEL_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PARSHIN_PICARD_THEOREM_B_FROM_STABLE_MODEL_AXIOMS {state.axioms.toList}"
  logInfo m!"PARSHIN_PICARD_THEOREM_B_FROM_STABLE_MODEL_TOTAL_DECLARATIONS {selected.size}"
  logInfo "PARSHIN_PICARD_THEOREM_B_FROM_STABLE_MODEL_KERNEL_PASSED"
