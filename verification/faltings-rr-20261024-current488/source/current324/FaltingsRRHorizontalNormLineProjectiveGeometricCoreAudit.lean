import RequestProject.DRR.Divisor.NormLineProjectiveGeometricCore

set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original geometric support requires ordinary kernel checking"
  for name in [
    ``ArithCoh.DRR.Divisor.baseSec_mul_eq_zero,
    ``ArithCoh.DRR.Divisor.sections_eq_zero_of_smul,
    ``ArithCoh.DRR.Divisor.H0_isTorsionFree,
    ``ArithCoh.DRR.Divisor.H0_projective] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original geometric support {name}: {axioms}"
