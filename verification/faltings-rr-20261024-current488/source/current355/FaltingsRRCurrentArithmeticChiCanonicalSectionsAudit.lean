import RequestProject.Faltings.ActualArithmeticChiCanonicalSections

set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original canonical sections audit requires ordinary kernel checking"
  for name in [
    ``ArithCoh.Faltings.ActualRR.actualKernelRowSection,
    ``ArithCoh.Faltings.ActualRR.actualFreeRowSection,
    ``ArithCoh.Faltings.ActualRR.actualIntegralCohomologyDeterminantDecomposition,
    ``ArithCoh.Faltings.ActualRR.actualIntegralCohomologyDeterminantDecomposition_eq] do
    liftIO <| IO.eprintln s!"CANONICAL_SECTIONS_AUDIT TYPE_BEGIN {name}"
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    liftIO <| IO.eprintln s!"CANONICAL_SECTIONS_AUDIT TYPE_RETURNED {name}"
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original canonical sections {name}: {axioms}"
    liftIO <| IO.eprintln s!"CANONICAL_SECTIONS_AUDIT FATAL_GATE_PASSED {name}"
