import RequestProject.Parshin.OddCompensation

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive declaration and recursive axiom audit of odd compensation. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "ODD_COMPENSATION_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.OddCompensation.Arithmetic,
    `RequestProject.Parshin.OddCompensation.OddSupport,
    `RequestProject.Parshin.OddCompensation.Pell,
    `RequestProject.Parshin.OddCompensation.Ledger,
    `RequestProject.Parshin.OddCompensation.Lattices,
    `RequestProject.Parshin.OddCompensation.Charts,
    `RequestProject.Parshin.OddCompensation.CriticalPoints,
    `RequestProject.Parshin.OddCompensation.Tower,
    `RequestProject.Parshin.OddCompensation.LocalAlgebra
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
            throwError m!"ODD_COMPENSATION_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"ODD_COMPENSATION_EMPTY_MODULE {modules[i]!}"
    logInfo m!"ODD_COMPENSATION_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"ODD_COMPENSATION_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"ODD_COMPENSATION_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"ODD_COMPENSATION_AXIOMS {state.axioms.toList}"
  logInfo m!"ODD_COMPENSATION_TOTAL_MODULES {modules.size}"
  logInfo m!"ODD_COMPENSATION_TOTAL_DECLARATIONS {selected.size}"
  logInfo "ODD_COMPENSATION_KERNEL_PASSED"

open ArithCoh.Parshin.OddCompensation
#print axioms signed_odd_compensation
#print axioms finite_budget
#print axioms height_budget
#print axioms pell_sharpness
#print axioms height_coefficient_optimal
#print axioms exact_ledger
#print axioms B2_unbounded_below
#print axioms residual_bound
#print axioms multiplication_lattice_order
#print axioms critical_locus
#print axioms distinct_critical_pair
#print axioms Tower.coordinateRing_not_reduced
#print axioms presentationCokernelEquiv
