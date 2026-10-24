import RequestProject.DRR.Divisor.TwistTensorCore

/- Mandatory importing full-type and fatal transitive standard-axiom gate for the original actual twist tensor maps. -/
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [
    `ArithCoh.DRR.Divisor.restrict_smul,
    `ArithCoh.DRR.Divisor.pushforward_smul,
    `ArithCoh.DRR.Divisor.unit_app_smul_eq_zero,
    `ArithCoh.DRR.Divisor.app_injective_of_isIso,
    `ArithCoh.DRR.Divisor.app_coord_eq_zero_of_unit_app_eq_zero,
    `ArithCoh.DRR.Divisor.app_twistDownUnit,
    `ArithCoh.DRR.Divisor.exists_twistDownUnit_section,
    `ArithCoh.DRR.Divisor.idealMulPresheaf,
    `ArithCoh.DRR.Divisor.idealMulPresheaf_tmul,
    `ArithCoh.DRR.Divisor.idealMulPresheaf_comp_unit,
    `ArithCoh.DRR.Divisor.idealMulKernel,
    `ArithCoh.DRR.Divisor.idealMulKernel_comp_ι,
    `ArithCoh.DRR.Divisor.frameEquiv,
    `ArithCoh.DRR.Divisor.le_image_preimage,
    `ArithCoh.DRR.Divisor.presheaf_map_map,
    `ArithCoh.DRR.Divisor.ring_map_map,
    `ArithCoh.DRR.Divisor.frameSection,
    `ArithCoh.DRR.Divisor.frameCoord,
    `ArithCoh.DRR.Divisor.frameCoord_smul_frameSection,
    `ArithCoh.DRR.Divisor.frameCoord_smul,
    `ArithCoh.DRR.Divisor.exists_eq_tmul_frameSection,
    `ArithCoh.DRR.Divisor.idealMulKernel_app_bijective,
    `ArithCoh.DRR.Divisor.idealMulKernel_sheafify_isIso,
    `ArithCoh.DRR.Divisor.twistDownTensorIso,
    `ArithCoh.DRR.Divisor.twistDownIdealTensorIso] do
    let err ← IO.getStderr
    err.putStrLn s!"TWIST_TENSOR AUDIT TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"TWIST_TENSOR AUDIT TYPE RETURNED {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original twist tensor owner {name}: {axioms}"
