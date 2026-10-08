import RequestProject.Parshin.PrymOneNodeBosonization

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive kernel and transitive dependency audit for every declaration
in this iteration. Standard curve, cover and plumbing inputs remain explicit. This audit proves none of those inputs. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PRYM_ONE_NODE_BOSONIZATION_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.Parshin.PrymOneNodeBosonization.FaltingsShift,
    `RequestProject.Parshin.PrymOneNodeBosonization.EvaluationMetric,
    `RequestProject.Parshin.PrymOneNodeBosonization.NodeRR,
    `RequestProject.Parshin.PrymOneNodeBosonization.BosonizedCost,
    `RequestProject.Parshin.PrymOneNodeBosonization.ActualCost,
    `RequestProject.Parshin.PrymOneNodeBosonization.KernelBridge,
    `RequestProject.Parshin.PrymOneNodeBosonization.AddendumConstants,
    `RequestProject.Parshin.PrymOneNodeBosonization.AddendumScaling,
    `RequestProject.Parshin.PrymOneNodeBosonization.ZeroModeInsertion,
    `RequestProject.Parshin.PrymOneNodeBosonization.InsertionCalibration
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
            throwError m!"PRYM_ONE_NODE_BOSONIZATION_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"PRYM_ONE_NODE_BOSONIZATION_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"PRYM_ONE_NODE_BOSONIZATION_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PRYM_ONE_NODE_BOSONIZATION_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PRYM_ONE_NODE_BOSONIZATION_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PRYM_ONE_NODE_BOSONIZATION_AXIOMS {state.axioms.toList}"
  logInfo m!"PRYM_ONE_NODE_BOSONIZATION_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"PRYM_ONE_NODE_BOSONIZATION_TOTAL_DECLARATIONS {selected.size}"
  logInfo "PRYM_ONE_NODE_BOSONIZATION_KERNEL_PASSED"

#check ArithCoh.Parshin.PrymOneNodeBosonization.actual_one_node_corrected_profile
#check ArithCoh.Parshin.PrymOneNodeBosonization.one_node_faltings_rr_pipeline
#check ArithCoh.Parshin.PrymOneNodeBosonization.raw_packet_expansion
#check ArithCoh.Parshin.PrymOneNodeBosonization.faltings_evaluation_norm_expansion
#check ArithCoh.Parshin.PrymOneNodeBosonization.bosonized_packet_cost
#check ArithCoh.Parshin.PrymOneNodeBosonization.partition_from_packet_profiles
#check ArithCoh.Parshin.PrymOneNodeBosonization.spectral_faltings_no_double_count

#check ArithCoh.Parshin.PrymOneNodeBosonization.induced_kernel_corrected_residual
#check ArithCoh.Parshin.PrymOneNodeBosonization.base_normalization_required
#check ArithCoh.Parshin.PrymOneNodeBosonization.zero_mode_insertion_from_cubic_errors
#check ArithCoh.Parshin.PrymOneNodeBosonization.normalized_period_insertion
#check ArithCoh.Parshin.PrymOneNodeBosonization.actual_kq_quillen_profile
#check ArithCoh.Parshin.PrymOneNodeBosonization.actual_kq_node_from_zero_mode_errors
#check ArithCoh.Parshin.PrymOneNodeBosonization.literal_and_insertion_shifts_force_delta
#check ArithCoh.Parshin.PrymOneNodeBosonization.AddendumScaling.addendum_determinant_power_law
#check ArithCoh.Parshin.PrymOneNodeBosonization.AddendumScaling.genus_three_packet_half_operator
#check ArithCoh.Parshin.PrymOneNodeBosonization.deligne_relation_from_fay
