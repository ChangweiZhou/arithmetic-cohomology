import RequestProject.Parshin.PrymTripodGreen

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive kernel and transitive dependency audit for every declaration
in this iteration. All electrical calculations use constructed networks and solved unit currents.
Continuous graph, actual geometric cover and analytic realization remain explicit
foundations; no global arithmetic BMY inequality is assumed or proved. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PRYM_TRIPOD_GREEN_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.Parshin.PrymTripodGreen.FourierBasis,
    `RequestProject.Parshin.PrymTripodGreen.KronReduction,
    `RequestProject.Parshin.PrymTripodGreen.Conductance,
    `RequestProject.Parshin.PrymTripodGreen.SpectralSums,
    `RequestProject.Parshin.PrymTripodGreen.GreenSolver,
    `RequestProject.Parshin.PrymTripodGreen.Resistance,
    `RequestProject.Parshin.PrymTripodGreen.Parseval,
    `RequestProject.Parshin.PrymTripodGreen.EdgeIntegral,
    `RequestProject.Parshin.PrymTripodGreen.BaseTripod,
    `RequestProject.Parshin.PrymTripodGreen.Theta,
    `RequestProject.Parshin.PrymTripodGreen.Tau,
    `RequestProject.Parshin.PrymTripodGreen.Results,
    `RequestProject.Parshin.PrymTripodGreen.AnalyticTransfer
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Array Nat := Array.replicate selectedModules.size 0
  let mut selected : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.allImportedModuleNames[idx.toNat]!
      for i in [:selectedModules.size] do
        if modName == selectedModules[i]! then
          unless (env.checked.get.find? name).isSome do
            throwError m!"PRYM_TRIPOD_GREEN_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"PRYM_TRIPOD_GREEN_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"PRYM_TRIPOD_GREEN_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PRYM_TRIPOD_GREEN_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PRYM_TRIPOD_GREEN_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PRYM_TRIPOD_GREEN_AXIOMS {state.axioms.toList}"
  logInfo m!"PRYM_TRIPOD_GREEN_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"PRYM_TRIPOD_GREEN_TOTAL_DECLARATIONS {selected.size}"
  logInfo "PRYM_TRIPOD_GREEN_KERNEL_PASSED"

#print axioms ArithCoh.Parshin.PrymTripodGreen.chargeResponse_poisson
#print axioms ArithCoh.Parshin.PrymTripodGreen.tripodResistance_eq_actual
#print axioms ArithCoh.Parshin.PrymTripodGreen.networkDefect_sharp_upper
#print ArithCoh.Parshin.PrymTripodGreen.networkDefect_sharp_upper
#print ArithCoh.Parshin.PrymTripodGreen.tripod_inverse_sixth_degree_from_remainders
