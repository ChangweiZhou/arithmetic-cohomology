import RequestProject.Faltings.ActualArithmeticChiGenericBoundary

set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original generic boundary audit requires ordinary kernel checking"
  for name in [
    ``ArithCoh.Faltings.ActualRR.actualBoundaryInclusion_generic_surjective,
    ``ArithCoh.Faltings.ActualRR.actualBoundaryInclusion_generic_injective,
    ``ArithCoh.Faltings.ActualRR.genericActualBoundaryEquiv,
    ``ArithCoh.Faltings.ActualRR.genericBoundaryRankEquality,
    ``ArithCoh.Faltings.ActualRR.genericBoundaryDeterminantScalar,
    ``ArithCoh.Faltings.ActualRR.genericBoundaryDeterminantScalar_ne_zero] do
    liftIO <| IO.eprintln s!"GENERIC_BOUNDARY_AUDIT TYPE_BEGIN {name}"
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    liftIO <| IO.eprintln s!"GENERIC_BOUNDARY_AUDIT TYPE_RETURNED {name}"
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original generic boundary {name}: {axioms}"
    liftIO <| IO.eprintln s!"GENERIC_BOUNDARY_AUDIT FATAL_GATE_PASSED {name}"
