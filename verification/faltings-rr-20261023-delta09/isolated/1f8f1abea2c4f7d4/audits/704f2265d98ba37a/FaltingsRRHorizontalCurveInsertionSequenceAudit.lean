import RequestProject.DRR.Divisor.CurveInsertionSequence

set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original curve insertion requires ordinary kernel checking"
  for name in [
    ``ArithCoh.DRR.Divisor.curveInsertionSheafSequence,
    ``ArithCoh.DRR.Divisor.curveInsertionSheafSequence_shortExact,
    ``ArithCoh.DRR.Divisor.curveInsertionQuotient_isQuasicoherent,
    ``ArithCoh.DRR.Divisor.curveInsertionExact,
    ``ArithCoh.DRR.Divisor.curveInsertionExact_injection,
    ``ArithCoh.DRR.Divisor.curveInsertionExact_projection,
    ``ArithCoh.DRR.Divisor.curveInsertionQuotientH0,
    ``ArithCoh.DRR.Divisor.curveInsertionQuotientH0_projective,
    ``ArithCoh.DRR.Divisor.curveInsertionQuotientH0_finite,
    ``ArithCoh.DRR.Divisor.curveInsertionQuotientH1_subsingleton,
    ``ArithCoh.DRR.Divisor.curveInsertionMiddleModel] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original curve insertion {name}: {axioms}"
