import RequestProject.Parshin.IndependentRegulator
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, _) in env.constants.toList do
    if (`ArithCoh.Parshin.IndependentRegulator).isPrefixOf n then
      unless (env.checked.get.find? n).isSome do
        throwError "Declaration not kernel checked: {n}"
      names := names.push n
  unless names.size > 30 do throwError "Incomplete independent-regulator import"
  let action : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  logInfo m!"INDEPENDENT_REGULATOR_DECLARATIONS {names.size}"
  logInfo m!"INDEPENDENT_REGULATOR_AXIOMS {state.axioms}"
  for a in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom: {a}"
  logInfo "INDEPENDENT_REGULATOR_KERNEL_PASSED"
