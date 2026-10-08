import RequestProject.Parshin.PrymRothSlope

open Lean Elab Command
set_option maxHeartbeats 0

/-! All declarations, including private/generated ones, in the nine
new implementation modules must have been checked by the kernel. The
audit also traverses every transitive axiom dependency. It does not
remove explicit geometric or analytic hypotheses from theorem types. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PRYM_ROTH_SLOPE_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.Parshin.PrymRothSlope.Proximity,
    `RequestProject.Parshin.PrymRothSlope.Approximation,
    `RequestProject.Parshin.PrymRothSlope.Pencil,
    `RequestProject.Parshin.PrymRothSlope.Slopes,
    `RequestProject.Parshin.PrymRothSlope.Endpoints,
    `RequestProject.Parshin.PrymRothSlope.RationalParameters,
    `RequestProject.Parshin.PrymRothSlope.Closure,
    `RequestProject.Parshin.PrymRothSlope.ActualProximity,
    `RequestProject.Parshin.PrymRothSlope.ActualClosure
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
            throwError m!"PRYM_ROTH_SLOPE_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"PRYM_ROTH_SLOPE_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"PRYM_ROTH_SLOPE_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PRYM_ROTH_SLOPE_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PRYM_ROTH_SLOPE_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PRYM_ROTH_SLOPE_AXIOMS {state.axioms.toList}"
  logInfo m!"PRYM_ROTH_SLOPE_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"PRYM_ROTH_SLOPE_TOTAL_DECLARATIONS {selected.size}"
  logInfo "PRYM_ROTH_SLOPE_KERNEL_PASSED"

#check ArithCoh.Parshin.PrymRothSlope.actual_boundary_roth_proximity
#check ArithCoh.Parshin.PrymRothSlope.actual_sharp_endpoints_from_roth
#check ArithCoh.Parshin.PrymRothSlope.fixed_pencil_half_epsilon_bound
#check ArithCoh.Parshin.PrymRothSlope.all_genus_half_epsilon_upper
#check ArithCoh.Parshin.PrymRothSlope.integerParameter_normalized_proximity_rate
#check ArithCoh.Parshin.PrymRothSlope.pellParameter_normalized_proximity_rate
