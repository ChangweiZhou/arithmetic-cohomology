import RequestProject.Parshin.PrymOneNodeRealization

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive kernel and transitive dependency audit for every declaration
in this iteration. Standard curve, cover and plumbing inputs remain explicit. This audit proves none of those inputs. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PRYM_ONE_NODE_REALIZATION_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.Parshin.PrymOneNodeRealization.ColumnSelection,
    `RequestProject.Parshin.PrymOneNodeRealization.CompactUniformity,
    `RequestProject.Parshin.PrymOneNodeRealization.ExactSequence,
    `RequestProject.Parshin.PrymOneNodeRealization.GlobalEvaluation,
    `RequestProject.Parshin.PrymOneNodeRealization.GlobalProducts,
    `RequestProject.Parshin.PrymOneNodeRealization.SelectedProducts,
    `RequestProject.Parshin.PrymOneNodeRealization.MetricProducer,
    `RequestProject.Parshin.PrymOneNodeRealization.KernelMetric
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
            throwError m!"PRYM_ONE_NODE_REALIZATION_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"PRYM_ONE_NODE_REALIZATION_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"PRYM_ONE_NODE_REALIZATION_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PRYM_ONE_NODE_REALIZATION_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PRYM_ONE_NODE_REALIZATION_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PRYM_ONE_NODE_REALIZATION_AXIOMS {state.axioms.toList}"
  logInfo m!"PRYM_ONE_NODE_REALIZATION_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"PRYM_ONE_NODE_REALIZATION_TOTAL_DECLARATIONS {selected.size}"
  logInfo "PRYM_ONE_NODE_REALIZATION_KERNEL_PASSED"

-- Concrete theorem types preserve the accepted foundations and scope.
#check ArithCoh.Parshin.PrymOneNodeRealization.genus_two_evaluation_census
#check ArithCoh.Parshin.PrymOneNodeRealization.effective_root_pencil
#check ArithCoh.Parshin.PrymOneNodeRealization.exists_good_global_ramified_squares
#check ArithCoh.Parshin.PrymOneNodeRealization.global_six_products_from_rr
#check ArithCoh.Parshin.PrymOneNodeRealization.selected_global_product_coordinates
#check ArithCoh.Parshin.PrymOneNodeRealization.geometricColumnSelection_weights
#check ArithCoh.Parshin.PrymOneNodeRealization.full_source_selected_products
#check ArithCoh.Parshin.PrymOneNodeRealization.tame_lifted_minor_surjective
#check ArithCoh.Parshin.PrymOneNodeRealization.cokernel_length_zero
#check ArithCoh.Parshin.PrymOneNodeRealization.compact_log_profile_uniform
#check ArithCoh.Parshin.PrymOneNodeRealization.adapted_kernel_determinant_isometry
#check ArithCoh.Parshin.PrymOneNodeRealization.descent_t24_actual_isometry

#check ArithCoh.Parshin.PrymOneNodeRealization.actual_multiplication_kernel_rank
#check ArithCoh.Parshin.PrymOneNodeRealization.exists_multiplication_split
#check ArithCoh.Parshin.PrymOneNodeRealization.stable_cover_saturation
#check ArithCoh.Parshin.PrymOneNodeRealization.OneNodePlumbingData.metric_profile
#check ArithCoh.Parshin.PrymOneNodeRealization.one_node_induced_kernel_from_plumbing

#check ArithCoh.Parshin.PrymOneNodeRealization.global_stable_product_frame
#check ArithCoh.Parshin.PrymOneNodeRealization.neckLength_root_cover
