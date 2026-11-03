import RequestProject.Parshin.PicardNodeWeierstrass.SquarefreeDiscriminant
open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive kernel and recursive axiom audit of the squarefree-discriminant
producer, with no ad hoc algebraic axioms accepted. -/
run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PICARD_NODE_SQUAREFREE_REQUIRES_PRIVATE_IMPORT_MODE"
  let moduleName : Name :=
    `RequestProject.Parshin.PicardNodeWeierstrass.SquarefreeDiscriminant
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut selected : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if env.allImportedModuleNames[idx.toNat]! == moduleName then
        unless (env.checked.get.find? name).isSome do
          throwError m!"PICARD_NODE_SQUAREFREE_UNCHECKED {name}"
        selected := selected.push name
  if selected.isEmpty then
    throwError "PICARD_NODE_SQUAREFREE_EMPTY"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PICARD_NODE_SQUAREFREE_UNVISITED {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PICARD_NODE_SQUAREFREE_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PICARD_NODE_SQUAREFREE_DECLARATIONS {selected.size}"
  logInfo m!"PICARD_NODE_SQUAREFREE_AXIOMS {state.axioms.toList}"
  logInfo "PICARD_NODE_SQUAREFREE_KERNEL_PASSED"
