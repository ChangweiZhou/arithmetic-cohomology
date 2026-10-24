import RequestProject.Faltings.ActualArithmeticChiCohomologyRows

set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original image input audit requires ordinary kernel checking"
  for name in [
    ``ArithCoh.Faltings.ActualRR.cohomologyKernelRow,
    ``ArithCoh.Faltings.ActualRR.cohomologyFreeRow,
    ``ArithCoh.Faltings.ActualRR.actualBoundaryInclusion,
    ``ArithCoh.Faltings.ActualRR.integralCohomologyNormalDifferential,
    ``ArithCoh.Faltings.ActualRR.integralCohomologyNormalDifferential_comm,
    ``ArithCoh.Faltings.ActualRR.cohomologyKernelDeterminant,
    ``ArithCoh.Faltings.ActualRR.cohomologyFreeDeterminant,
    ``ArithCoh.Faltings.ActualRR.integralCohomologyDeterminantDecomposition,
    ``ArithCoh.Faltings.ActualRR.integralCohomologyDeterminantDecomposition_sections] do
    liftIO <| IO.eprintln s!"ORIGINAL_IMAGE_INPUT_AUDIT TYPE_BEGIN {name}"
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    liftIO <| IO.eprintln s!"ORIGINAL_IMAGE_INPUT_AUDIT TYPE_RETURNED {name}"
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original image input {name}: {axioms}"
    liftIO <| IO.eprintln s!"ORIGINAL_IMAGE_INPUT_AUDIT FATAL_GATE_PASSED {name}"
