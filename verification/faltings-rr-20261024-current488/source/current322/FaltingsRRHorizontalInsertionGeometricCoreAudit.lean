import RequestProject.DRR.Divisor.InsertionGeometricCore

set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "The original insertion geometric core requires ordinary kernel checking"
  for name in [
    ``ArithCoh.DRR.Divisor.insertionSequence_shortExact,
    ``ArithCoh.DRR.Divisor.abelianInsertionSequence_shortExact,
    ``ArithCoh.DRR.Divisor.restrictQuot_linearEquiv,
    ``ArithCoh.DRR.Divisor.restrictQuot_H_subsingleton,
    ``ArithCoh.DRR.Divisor.module_finite_of_subsingleton,
    ``ArithCoh.DRR.Divisor.RelEffCartierDivisor.restrict_isQuasicoherent,
    ``ArithCoh.DRR.Divisor.RelEffCartierDivisor.restrictQuot_H_subsingleton,
    ``ArithCoh.DRR.Divisor.insertion_comm₁,
    ``ArithCoh.DRR.Divisor.insertion_comm₂,
    ``ArithCoh.DRR.Divisor.finite_restrict_H0] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original insertion geometric core {name}: {axioms}"
