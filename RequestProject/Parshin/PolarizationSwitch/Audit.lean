import RequestProject.Parshin.PolarizationSwitch.Algebra
import RequestProject.Parshin.PolarizationSwitch.Transfer
import RequestProject.Parshin.PolarizationSwitch.GenericQuotient
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let names : Array Name := #[
    `ArithCoh.Parshin.PolarizationSwitch.quartic,
    `ArithCoh.Parshin.PolarizationSwitch.gx,
    `ArithCoh.Parshin.PolarizationSwitch.gy,
    `ArithCoh.Parshin.PolarizationSwitch.gz,
    `ArithCoh.Parshin.PolarizationSwitch.euler_identity,
    `ArithCoh.Parshin.PolarizationSwitch.gradient_zero_only_origin,
    `ArithCoh.Parshin.PolarizationSwitch.projective_jacobian_exclusion,
    `ArithCoh.Parshin.PolarizationSwitch.completed_square_x,
    `ArithCoh.Parshin.PolarizationSwitch.completed_square_y,
    `ArithCoh.Parshin.PolarizationSwitch.completed_square_z,
    `ArithCoh.Parshin.PolarizationSwitch.evenQuarticJ,
    `ArithCoh.Parshin.PolarizationSwitch.quotient_x_j,
    `ArithCoh.Parshin.PolarizationSwitch.quotient_y_j,
    `ArithCoh.Parshin.PolarizationSwitch.quotient_z_j,
    `ArithCoh.Parshin.PolarizationSwitch.a6,
    `ArithCoh.Parshin.PolarizationSwitch.a4,
    `ArithCoh.Parshin.PolarizationSwitch.a2,
    `ArithCoh.Parshin.PolarizationSwitch.a0,
    `ArithCoh.Parshin.PolarizationSwitch.normalization,
    `ArithCoh.Parshin.PolarizationSwitch.quotient1,
    `ArithCoh.Parshin.PolarizationSwitch.quotient2,
    `ArithCoh.Parshin.PolarizationSwitch.normalization_quotient1,
    `ArithCoh.Parshin.PolarizationSwitch.normalization_quotient2,
    `ArithCoh.Parshin.PolarizationSwitch.source_cubic_c6_zero,
    `ArithCoh.Parshin.PolarizationSwitch.source_quartic_I_zero,
    `ArithCoh.Parshin.PolarizationSwitch.source_quartic_J,
    `ArithCoh.Parshin.PolarizationSwitch.source_quartic_J_nonzero,
    `ArithCoh.Parshin.PolarizationSwitch.elliptic_isogeny_identity,
    `ArithCoh.Parshin.PolarizationSwitch.fixed_degree_arithmetic,
    `ArithCoh.Parshin.PolarizationSwitch.labelled_path_card,
    `ArithCoh.Parshin.PolarizationSwitch.signed_row7_identity,
    `ArithCoh.Parshin.PolarizationSwitch.ordinaryScore,
    `ArithCoh.Parshin.PolarizationSwitch.heightScore,
    `ArithCoh.Parshin.PolarizationSwitch.noether_score,
    `ArithCoh.Parshin.PolarizationSwitch.exact_score_transfer,
    `ArithCoh.Parshin.PolarizationSwitch.improvement_gate,
    `ArithCoh.Parshin.PolarizationSwitch.fixed_degree_lower_allowance,
    `ArithCoh.Parshin.PolarizationSwitch.reject_consumed_saving,
    `ArithCoh.Parshin.PolarizationSwitch.leading_saving,
    `ArithCoh.Parshin.PolarizationSwitch.contact_transfer,
    `ArithCoh.Parshin.PolarizationSwitch.cusp_line_contact_after_erasure,
    `ArithCoh.Parshin.PolarizationSwitch.exponent_saving,
    `ArithCoh.Parshin.PolarizationSwitch.sourceBinary,
    `ArithCoh.Parshin.PolarizationSwitch.sourceAffine,
    `ArithCoh.Parshin.PolarizationSwitch.source_sign_involution,
    `ArithCoh.Parshin.PolarizationSwitch.generic_elliptic_quotient,
    `ArithCoh.Parshin.PolarizationSwitch.sourceBinaryDerivative,
    `ArithCoh.Parshin.PolarizationSwitch.fixed_quotient_bezout,
    `ArithCoh.Parshin.PolarizationSwitch.fixed_quotient_separable,
    `ArithCoh.Parshin.PolarizationSwitch.binaryQuarticJ,
    `ArithCoh.Parshin.PolarizationSwitch.fixed_quotient_j]
  let env ← getEnv
  for n in names do
    unless (env.checked.get.find? n).isSome do throwError "Missing kernel declaration {n}"
  let action : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  logInfo m!"POLARIZATION_SWITCH_DECLARATIONS {names.size}"
  logInfo m!"POLARIZATION_SWITCH_AXIOMS {state.axioms}"
  for a in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do throwError "Unexpected axiom {a}"
  logInfo "POLARIZATION_SWITCH_KERNEL_PASSED"
