import RequestProject.Parshin.PolarizationSwitch.Review
import Lean.Util.CollectAxioms

open Lean Elab Command
run_cmd do
  let names : Array Name := #[
    `ArithCoh.Parshin.PolarizationSwitch.Review.inCluster,
    `ArithCoh.Parshin.PolarizationSwitch.Review.mixedCount,
    `ArithCoh.Parshin.PolarizationSwitch.Review.all_pairs_cap,
    `ArithCoh.Parshin.PolarizationSwitch.Review.selected_pair_attains_cap,
    `ArithCoh.Parshin.PolarizationSwitch.Review.rational_pair_unmixed,
    `ArithCoh.Parshin.PolarizationSwitch.Review.rational_quartic_pairs,
    `ArithCoh.Parshin.PolarizationSwitch.Review.quartic_pairs_half,
    `ArithCoh.Parshin.PolarizationSwitch.Review.rootPairs,
    `ArithCoh.Parshin.PolarizationSwitch.Review.pair_inventory,
    `ArithCoh.Parshin.PolarizationSwitch.Review.rotation,
    `ArithCoh.Parshin.PolarizationSwitch.Review.reflection,
    `ArithCoh.Parshin.PolarizationSwitch.Review.orderedPair,
    `ArithCoh.Parshin.PolarizationSwitch.Review.pairOrbit,
    `ArithCoh.Parshin.PolarizationSwitch.Review.dihedral_relations,
    `ArithCoh.Parshin.PolarizationSwitch.Review.five_orbit_partition,
    `ArithCoh.Parshin.PolarizationSwitch.Review.five_orbit_sizes,
    `ArithCoh.Parshin.PolarizationSwitch.Review.orbit_mixed_count_constant,
    `ArithCoh.Parshin.PolarizationSwitch.Review.extension_does_not_improve_weight,
    `ArithCoh.Parshin.PolarizationSwitch.Review.measuredCost,
    `ArithCoh.Parshin.PolarizationSwitch.Review.measuredCost_pos,
    `ArithCoh.Parshin.PolarizationSwitch.Review.norm_parity_counterexample,
    `ArithCoh.Parshin.PolarizationSwitch.Review.seven_place_sum,
    `ArithCoh.Parshin.PolarizationSwitch.Review.selected_finite_entries,
    `ArithCoh.Parshin.PolarizationSwitch.Review.selected_field_penalty,
    `ArithCoh.Parshin.PolarizationSwitch.Review.source_partition,
    `ArithCoh.Parshin.PolarizationSwitch.Review.unmeasured_remainder_can_change_sign]
  let env ← getEnv
  for n in names do
    unless (env.checked.get.find? n).isSome do
      throwError "Missing kernel declaration {n}"
  let action : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for a in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  logInfo m!"REVIEW_DECLARATIONS {names.size}"
  logInfo m!"REVIEW_AXIOMS {state.axioms}"
  logInfo "REVIEW_KERNEL_PASSED"
