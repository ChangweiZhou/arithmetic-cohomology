import RequestProject.Parshin.PicardCompletedCharacters.CoverInjection
import RequestProject.Parshin.PicardCompletedCharacters.ZeroPart
import RequestProject.Parshin.PicardCompletedCharacters.Grading

open Lean Elab Command
set_option maxHeartbeats 0



run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PICARD_COMPLETED_CHARACTERS_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.PicardCompletedCharacters.Slices,
    `RequestProject.Parshin.PicardCompletedCharacters.Projection,
    `RequestProject.Parshin.PicardCompletedCharacters.Products,
    `RequestProject.Parshin.PicardCompletedCharacters.ZeroPart,
    `RequestProject.Parshin.PicardCompletedCharacters.Multiplication,
    `RequestProject.Parshin.PicardCompletedCharacters.CoverInjection,
    `RequestProject.Parshin.PicardCompletedCharacters.Grading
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
            throwError m!"PICARD_COMPLETED_CHARACTERS_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"PICARD_COMPLETED_CHARACTERS_EMPTY_MODULE {modules[i]!}"
    logInfo m!"PICARD_COMPLETED_CHARACTERS_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PICARD_COMPLETED_CHARACTERS_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PICARD_COMPLETED_CHARACTERS_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PICARD_COMPLETED_CHARACTERS_AXIOMS {state.axioms.toList}"
  logInfo m!"PICARD_COMPLETED_CHARACTERS_TOTAL_DECLARATIONS {selected.size}"
  logInfo "PICARD_COMPLETED_CHARACTERS_KERNEL_PASSED"
