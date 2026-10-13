import RequestProject.Parshin.GlobalConjugacy
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut theorems := 0
  for (n,info) in env.constants.toList do
    if (`ArithCoh.Parshin.GlobalConjugacy).isPrefixOf n then
      unless (env.checked.get.find? n).isSome do
        throwError "Declaration not kernel checked: {n}"
      names := names.push n
      if let .thmInfo _ := info then theorems := theorems+1
  unless names.size > 100 do throwError "Incomplete global conjugacy import"
  let action : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_,state) := (action.run env).run {}
  for a in state.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains a do
      throwError "Unexpected axiom: {a}"
  logInfo m!"GLOBAL_CONJUGACY_DECLARATIONS {names.size}"
  logInfo m!"GLOBAL_CONJUGACY_THEOREMS_WITH_AUXILIARIES {theorems}"
  logInfo m!"GLOBAL_CONJUGACY_AXIOMS {state.axioms}"
  logInfo "GLOBAL_CONJUGACY_KERNEL_PASSED"
