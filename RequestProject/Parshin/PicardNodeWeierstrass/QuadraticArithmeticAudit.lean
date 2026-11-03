import RequestProject.Parshin.PicardNodeWeierstrass.QuadraticArithmetic
open Lean Elab Command
set_option maxHeartbeats 0

/-! Recursive kernel and standard-axiom gate for the actual Picard
quadratic-discriminant fraction-integrality statement. -/
run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PICARD_QUADRATIC_ARITHMETIC_REQUIRES_PRIVATE_IMPORT_MODE"
  let moduleName : Name :=
    `RequestProject.Parshin.PicardNodeWeierstrass.QuadraticArithmetic
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut selected : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if env.allImportedModuleNames[idx.toNat]! == moduleName then
        unless (env.checked.get.find? name).isSome do
          throwError m!"PICARD_QUADRATIC_ARITHMETIC_UNCHECKED {name}"
        selected := selected.push name
  if selected.isEmpty then
    throwError "PICARD_QUADRATIC_ARITHMETIC_EMPTY"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PICARD_QUADRATIC_ARITHMETIC_UNVISITED {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PICARD_QUADRATIC_ARITHMETIC_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PICARD_QUADRATIC_ARITHMETIC_DECLARATIONS {selected.size}"
  logInfo m!"PICARD_QUADRATIC_ARITHMETIC_AXIOMS {state.axioms.toList}"
  logInfo "PICARD_QUADRATIC_ARITHMETIC_KERNEL_PASSED"
