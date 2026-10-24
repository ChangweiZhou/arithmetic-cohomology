import RequestProject.DRR.InsertionMaps.ProjectiveCechExactGeometric
import RequestProject.SerreLambda.CommonCechFiniteModel

set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "The original projective Cech exactness audit requires ordinary kernel checking"
  for name in [
    ``ArithCoh.DRR.InsertionMaps.ProjectiveCech.abelianSequence_shortExact,
    ``ArithCoh.DRR.InsertionMaps.ProjectiveCech.cochain_injective,
    ``ArithCoh.DRR.InsertionMaps.ProjectiveCech.sections_surjective,
    ``ArithCoh.DRR.InsertionMaps.ProjectiveCech.cochain_surjective,
    ``ArithCoh.DRR.InsertionMaps.ProjectiveCech.cochain_exact,
    ``ArithCoh.DRR.InsertionMaps.ProjectiveCech.cochainRow,
    ``ArithCoh.DRR.InsertionMaps.ProjectiveCech.differential,
    ``ArithCoh.DRR.InsertionMaps.ProjectiveCech.differential_comp,
    ``ArithCoh.DRR.InsertionMaps.ProjectiveCech.consecutiveRows,
    ``ArithCoh.DRR.InsertionMaps.ProjectiveCech.kernel_H2_boundary,
    ``ArithCoh.DRR.InsertionMaps.ProjectiveCech.smartDifferential,
    ``ArithCoh.DRR.InsertionMaps.ProjectiveCech.smartExact,
    ``ArithCoh.DRR.InsertionMaps.ProjectiveCech.smartExact_row0_i,
    ``ArithCoh.DRR.InsertionMaps.ProjectiveCech.smartExact_row0_q] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original projective Cech exactness {name}: {axioms}"
