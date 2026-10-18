import RequestProject.Parshin.PicardCompletedIntegralClosure.DomainBirational
import RequestProject.Parshin.PicardCompletedIntegralClosure.ParameterRegularity

/-! Focused, recursive proof-declaration and axiom audit of the new concrete
completed cubic source-domain / denominator results. -/
open Lean Elab Command
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PICARD_DOMAIN_BIRATIONAL_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.PicardCompletedIntegralClosure.DomainBirational,
    `RequestProject.Parshin.PicardCompletedIntegralClosure.ParameterRegularity
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut selected : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if modules.contains env.allImportedModuleNames[idx.toNat]! then
        unless (env.checked.get.find? name).isSome do
          throwError m!"PICARD_DOMAIN_BIRATIONAL_UNCHECKED {name}"
        selected := selected.push name
  if selected.isEmpty then
    throwError "PICARD_DOMAIN_BIRATIONAL_EMPTY_MODULE"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PICARD_DOMAIN_BIRATIONAL_UNVISITED {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PICARD_DOMAIN_BIRATIONAL_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PICARD_DOMAIN_BIRATIONAL_DECLARATIONS {selected.size}"
  logInfo m!"PICARD_DOMAIN_BIRATIONAL_AXIOMS {state.axioms.toList}"
  logInfo "PICARD_DOMAIN_BIRATIONAL_KERNEL_PASSED"
