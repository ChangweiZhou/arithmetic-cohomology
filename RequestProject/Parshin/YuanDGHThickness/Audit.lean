import RequestProject.Parshin.YuanDGHThickness

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive declaration and recursive axiom audit of the Yuan–DGH thickness audit package. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "YUAN_DGH_THICKNESS_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.YuanDGHThickness.Residual,
    `RequestProject.Parshin.YuanDGHThickness.GraphCorrection,
    `RequestProject.Parshin.YuanDGHThickness.DegreeObstruction,
    `RequestProject.Parshin.YuanDGHThickness.HeightConsumer,
    `RequestProject.Parshin.YuanDGHThickness.CubicUnits,
    `RequestProject.Parshin.YuanDGHThickness.ArithmeticStress,
    `RequestProject.Parshin.YuanDGHThickness.CianiBridge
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
            throwError m!"YUAN_DGH_THICKNESS_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"YUAN_DGH_THICKNESS_EMPTY_MODULE {modules[i]!}"
    logInfo m!"YUAN_DGH_THICKNESS_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"YUAN_DGH_THICKNESS_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"YUAN_DGH_THICKNESS_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"YUAN_DGH_THICKNESS_AXIOMS {state.axioms.toList}"
  logInfo m!"YUAN_DGH_THICKNESS_TOTAL_MODULES {modules.size}"
  logInfo m!"YUAN_DGH_THICKNESS_TOTAL_DECLARATIONS {selected.size}"
  logInfo "YUAN_DGH_THICKNESS_KERNEL_PASSED"
