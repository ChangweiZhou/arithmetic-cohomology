import RequestProject.Parshin.PolarizationSwitch.SplitFirst
import Lean.Util.CollectAxioms

open Lean Elab Command
run_cmd do
  let names : Array Name := #[
    `ArithCoh.Parshin.PolarizationSwitch.SplitFirst.branchQuartic,
    `ArithCoh.Parshin.PolarizationSwitch.SplitFirst.genusTwoSextic,
    `ArithCoh.Parshin.PolarizationSwitch.SplitFirst.cleared_genus_two_equation,
    `ArithCoh.Parshin.PolarizationSwitch.SplitFirst.rational_branch_one,
    `ArithCoh.Parshin.PolarizationSwitch.SplitFirst.rational_branch_two,
    `ArithCoh.Parshin.PolarizationSwitch.SplitFirst.quadratic_factor_discriminant,
    `ArithCoh.Parshin.PolarizationSwitch.SplitFirst.quartic_resolvent_factorization,
    `ArithCoh.Parshin.PolarizationSwitch.SplitFirst.resolvent_quadratic_splits,
    `ArithCoh.Parshin.PolarizationSwitch.SplitFirst.limitQuartic,
    `ArithCoh.Parshin.PolarizationSwitch.SplitFirst.limit_quartic_squared_coordinate_form,
    `ArithCoh.Parshin.PolarizationSwitch.SplitFirst.limit_minor_xy,
    `ArithCoh.Parshin.PolarizationSwitch.SplitFirst.limit_minor_xz,
    `ArithCoh.Parshin.PolarizationSwitch.SplitFirst.limit_minor_norm,
    `ArithCoh.Parshin.PolarizationSwitch.SplitFirst.limit_minor_nonzero,
    `ArithCoh.Parshin.PolarizationSwitch.SplitFirst.double_conic_completion,
    `ArithCoh.Parshin.PolarizationSwitch.SplitFirst.localPetriMatrix,
    `ArithCoh.Parshin.PolarizationSwitch.SplitFirst.localPetriMatrix_det,
    `ArithCoh.Parshin.PolarizationSwitch.SplitFirst.localPetriMatrix_det_unit_coefficient]
  let env ← getEnv
  for n in names do
    unless (env.checked.get.find? n).isSome do
      throwError "Missing kernel declaration {n}"
  let action : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for a in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  logInfo m!"SPLIT_FIRST_DECLARATIONS {names.size}"
  logInfo m!"SPLIT_FIRST_AXIOMS {state.axioms}"
  logInfo "SPLIT_FIRST_KERNEL_PASSED"
