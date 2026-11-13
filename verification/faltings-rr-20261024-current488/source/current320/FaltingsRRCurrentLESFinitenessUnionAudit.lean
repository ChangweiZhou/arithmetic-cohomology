import RequestProject.PNCohomology.LESFiniteness
import RequestProject.SerreLambda.CommonCechFiniteModel
import RequestProject.TwistGeneration.KernelLinearSequencesCore

set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original LES and actual common-Čech/kernel union require ordinary kernel checking"
  for name in [
    ``ArithCoh.SheafCoh.shortActHom,
    ``ArithCoh.SheafCoh.extConnR,
    ``ArithCoh.SheafCoh.extConnR_apply,
    ``ArithCoh.SheafCoh.range_H'mapR_g_eq_ker_extConnR,
    ``ArithCoh.SheafCoh.range_H'mapR_f_eq_ker_H'mapR_g,
    ``ArithCoh.SheafCoh.finite_H_X₃_of_short_exact,
    ``ArithCoh.SheafCoh.finite_H_X₂_of_short_exact] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original LES {name}: {axioms}"
