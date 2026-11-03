import RequestProject.Parshin.PicardXLB

open Lean Elab Command
set_option maxHeartbeats 0



run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PARSHIN_XLB_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.PicardXLB.NodeAlgebra,
    `RequestProject.Parshin.PicardXLB.PadicBranch,
    `RequestProject.Parshin.PicardXLB.ClusterDiscriminant,
    `RequestProject.Parshin.PicardXLB.ChartRings,
    `RequestProject.Parshin.PicardXLB.Integrality,
    `RequestProject.Parshin.PicardXLB.Thickness,
    `RequestProject.Parshin.PicardXLB.Birational,
    `RequestProject.Parshin.PicardXLB.CollisionFactorization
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
            throwError m!"PARSHIN_XLB_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"PARSHIN_XLB_EMPTY_MODULE {modules[i]!}"
    logInfo m!"PARSHIN_XLB_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PARSHIN_XLB_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PARSHIN_XLB_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PARSHIN_XLB_AXIOMS {state.axioms.toList}"
  logInfo m!"PARSHIN_XLB_TOTAL_DECLARATIONS {selected.size}"
  logInfo "PARSHIN_XLB_KERNEL_PASSED"
