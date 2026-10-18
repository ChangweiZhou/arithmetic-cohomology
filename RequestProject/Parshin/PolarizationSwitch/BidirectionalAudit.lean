import RequestProject.Parshin.Bidirectional
import Lean.Util.CollectAxioms

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let prefixes := #[`ArithCoh.Parshin.PolarizationSwitch.Reconstruction,
    `ArithCoh.Parshin.PolarizationSwitch.ReconstructionDivisors,
    `ArithCoh.Parshin.PolarizationSwitch.ContactParity,
    `ArithCoh.Parshin.IndependentRegulator.Bielliptic]
  let mut names : Array Name := #[]
  let mut theorems := 0
  for (n,info) in env.constants.toList do
    if prefixes.any (·.isPrefixOf n) then
      unless (env.checked.get.find? n).isSome do
        throwError "Declaration not kernel checked: {n}"
      names := names.push n
      if let .thmInfo _ := info then theorems := theorems+1
  unless names.size > 120 do throwError "Incomplete bidirectional import"
  let action : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_,state) := (action.run env).run {}
  for a in state.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains a do
      throwError "Unexpected axiom: {a}"
  logInfo m!"BIDIRECTIONAL_DECLARATIONS {names.size}"
  logInfo m!"BIDIRECTIONAL_THEOREMS_WITH_AUXILIARIES {theorems}"
  logInfo m!"BIDIRECTIONAL_AXIOMS {state.axioms}"
  logInfo "BIDIRECTIONAL_KERNEL_PASSED"
