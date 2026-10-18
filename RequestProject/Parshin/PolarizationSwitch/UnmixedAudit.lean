import RequestProject.Parshin.PolarizationSwitch.Unmixed
import Lean.Util.CollectAxioms

open Lean Elab Command
run_cmd do
  let names : Array Name := #[
    `ArithCoh.Parshin.PolarizationSwitch.Unmixed.cuspQuartic,
    `ArithCoh.Parshin.PolarizationSwitch.Unmixed.normalizationSextic,
    `ArithCoh.Parshin.PolarizationSwitch.Unmixed.quadratic_normalization,
    `ArithCoh.Parshin.PolarizationSwitch.Unmixed.affine_quadratic_form,
    `ArithCoh.Parshin.PolarizationSwitch.Unmixed.tailCubic,
    `ArithCoh.Parshin.PolarizationSwitch.Unmixed.tail_equation_coefficient,
    `ArithCoh.Parshin.PolarizationSwitch.Unmixed.exact_node_overlap,
    `ArithCoh.Parshin.PolarizationSwitch.Unmixed.source_target_moving_ledger,
    `ArithCoh.Parshin.PolarizationSwitch.Unmixed.normalized_node_and_weight,
    `ArithCoh.Parshin.PolarizationSwitch.Unmixed.reconstruction_discriminant_product]
  let env ← getEnv
  for n in names do
    unless (env.checked.get.find? n).isSome do
      throwError "Missing kernel declaration {n}"
  let action : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for a in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  logInfo m!"UNMIXED_DECLARATIONS {names.size}"
  logInfo m!"UNMIXED_AXIOMS {state.axioms}"
  logInfo "UNMIXED_KERNEL_PASSED"
