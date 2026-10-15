import RequestProject.Parshin.ModularPacketPowerStress
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut theorems := 0
  for (n,info) in env.constants.toList do
    if (`ArithCoh.Parshin.ModularPacketPowerStress).isPrefixOf n then
      unless (env.checked.get.find? n).isSome do
        throwError "Declaration not kernel checked: {n}"
      names := names.push n
      if let .thmInfo _ := info then theorems := theorems+1
  unless names.size > 400 do throwError "Incomplete modular packet/power stress import"
  let action : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_,state) := (action.run env).run {}
  for a in state.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains a do
      throwError "Unexpected dependency: {a}"
  logInfo m!"MODULAR_PACKET_POWER_STRESS_DECLARATIONS {names.size}"
  logInfo m!"MODULAR_PACKET_POWER_STRESS_THEOREMS_WITH_AUXILIARIES {theorems}"
  logInfo m!"MODULAR_PACKET_POWER_STRESS_AXIOMS {state.axioms}"
  logInfo "MODULAR_PACKET_POWER_STRESS_KERNEL_PASSED"
