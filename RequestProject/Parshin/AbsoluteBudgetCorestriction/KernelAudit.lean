import RequestProject.Parshin.AbsoluteBudgetCorestriction
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut theorems := 0
  for (n,info) in env.constants.toList do
    if (`ArithCoh.Parshin.AbsoluteBudgetCorestriction).isPrefixOf n then
      unless (env.checked.get.find? n).isSome do
        throwError "Declaration not kernel checked: {n}"
      names := names.push n
      if let .thmInfo _ := info then theorems := theorems+1
  unless names.size > 400 do throwError "Incomplete absolute budget corestriction import"
  let action : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_,state) := (action.run env).run {}
  for a in state.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains a do
      throwError "Unexpected dependency: {a}"
  logInfo m!"ABSOLUTE_BUDGET_CORESTRICTION_DECLARATIONS {names.size}"
  logInfo m!"ABSOLUTE_BUDGET_CORESTRICTION_THEOREMS_WITH_AUXILIARIES {theorems}"
  logInfo m!"ABSOLUTE_BUDGET_CORESTRICTION_AXIOMS {state.axioms}"
  logInfo "ABSOLUTE_BUDGET_CORESTRICTION_KERNEL_PASSED"
