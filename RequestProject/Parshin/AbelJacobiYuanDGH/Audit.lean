import RequestProject.Parshin.AbelJacobiYuanDGH

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive declaration and recursive axiom audit of the Abel–Jacobi Yuan–DGH bridge package. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "ABEL_JACOBI_YUAN_DGH_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.AbelJacobiYuanDGH.Pairing,
    `RequestProject.Parshin.AbelJacobiYuanDGH.AbelPullback,
    `RequestProject.Parshin.AbelJacobiYuanDGH.Multipoint,
    `RequestProject.Parshin.AbelJacobiYuanDGH.CoordinateChange,
    `RequestProject.Parshin.AbelJacobiYuanDGH.DifferenceMap,
    `RequestProject.Parshin.AbelJacobiYuanDGH.CanonicalTranslation,
    `RequestProject.Parshin.AbelJacobiYuanDGH.CianiFactorization,
    `RequestProject.Parshin.AbelJacobiYuanDGH.PositiveIntersection,
    `RequestProject.Parshin.AbelJacobiYuanDGH.DGHConsumer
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
            throwError m!"ABEL_JACOBI_YUAN_DGH_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"ABEL_JACOBI_YUAN_DGH_EMPTY_MODULE {modules[i]!}"
    logInfo m!"ABEL_JACOBI_YUAN_DGH_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"ABEL_JACOBI_YUAN_DGH_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"ABEL_JACOBI_YUAN_DGH_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"ABEL_JACOBI_YUAN_DGH_AXIOMS {state.axioms.toList}"
  logInfo m!"ABEL_JACOBI_YUAN_DGH_TOTAL_MODULES {modules.size}"
  logInfo m!"ABEL_JACOBI_YUAN_DGH_TOTAL_DECLARATIONS {selected.size}"
  logInfo "ABEL_JACOBI_YUAN_DGH_KERNEL_PASSED"
