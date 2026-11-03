import RequestProject.Parshin.PicardDirectDeligneSection

open Lean Elab Command
set_option maxHeartbeats 0



run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PARSHIN_PICARD_DIRECT_DELIGNE_SECTION_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.PicardDirectDeligneSection.TensorCube,
    `RequestProject.Parshin.PicardDirectDeligneSection.Naturality,
    `RequestProject.Parshin.PicardDirectDeligneSection.LocalOrder,
    `RequestProject.Parshin.PicardDirectDeligneSection.LocalRealization,
    `RequestProject.Parshin.PicardDirectDeligneSection.CompactMetric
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
            throwError m!"PARSHIN_PICARD_DIRECT_DELIGNE_SECTION_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"PARSHIN_PICARD_DIRECT_DELIGNE_SECTION_EMPTY_MODULE {modules[i]!}"
    logInfo m!"PARSHIN_PICARD_DIRECT_DELIGNE_SECTION_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PARSHIN_PICARD_DIRECT_DELIGNE_SECTION_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PARSHIN_PICARD_DIRECT_DELIGNE_SECTION_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PARSHIN_PICARD_DIRECT_DELIGNE_SECTION_AXIOMS {state.axioms.toList}"
  logInfo m!"PARSHIN_PICARD_DIRECT_DELIGNE_SECTION_TOTAL_DECLARATIONS {selected.size}"
  logInfo "PARSHIN_PICARD_DIRECT_DELIGNE_SECTION_KERNEL_PASSED"
