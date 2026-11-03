import RequestProject.Parshin.IterationThirtySix.NetWitness
import RequestProject.Parshin.IterationThirtySix.CharacteristicTwo
import RequestProject.Parshin.IterationThirtySix.NodalDiagonal
import RequestProject.Parshin.IterationThirtySix.NodalLocalization
import RequestProject.Parshin.IterationThirtySeven.IntegralJ
import RequestProject.Parshin.IterationThirtySeven.PrimeParameter
import RequestProject.Parshin.IterationThirtySeven.NormalizedBudget
import RequestProject.Parshin.IterationThirtySeven.RamificationBudget
import RequestProject.Parshin.IterationThirtySeven.LegendrePolynomial

open Lean Elab Command
set_option maxHeartbeats 0



run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "GENUS3_ITERATIONS36_37_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.IterationThirtySix.NetWitness,
    `RequestProject.Parshin.IterationThirtySix.CharacteristicTwo,
    `RequestProject.Parshin.IterationThirtySix.NodalDiagonal,
    `RequestProject.Parshin.IterationThirtySix.NodalLocalization,
    `RequestProject.Parshin.IterationThirtySeven.IntegralJ,
    `RequestProject.Parshin.IterationThirtySeven.PrimeParameter,
    `RequestProject.Parshin.IterationThirtySeven.NormalizedBudget,
    `RequestProject.Parshin.IterationThirtySeven.RamificationBudget,
    `RequestProject.Parshin.IterationThirtySeven.LegendrePolynomial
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
            throwError m!"GENUS3_ITERATIONS36_37_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"GENUS3_ITERATIONS36_37_EMPTY_MODULE {modules[i]!}"
    logInfo m!"GENUS3_ITERATIONS36_37_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"GENUS3_ITERATIONS36_37_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"GENUS3_ITERATIONS36_37_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"GENUS3_ITERATIONS36_37_AXIOMS {state.axioms.toList}"
  logInfo m!"GENUS3_ITERATIONS36_37_TOTAL_DECLARATIONS {selected.size}"
  logInfo "GENUS3_ITERATIONS36_37_KERNEL_PASSED"
