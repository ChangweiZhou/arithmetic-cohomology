import RequestProject.DRR.InsertionMaps.SmartTruncationExact

/- Plain importing audit for the unchanged original module body. -/
#check @ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleInjection
#check @ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleProjection
#check @ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleInjection_injective
#check @ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleRow_exact
#check @ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleProjection_surjective
#check @ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleRow
#check @ArithCoh.DRR.InsertionMaps.SmartTruncation.differential
#check @ArithCoh.DRR.InsertionMaps.SmartTruncation.exactTwoTerm
#print axioms ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleInjection
#print axioms ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleProjection
#print axioms ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleInjection_injective
#print axioms ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleRow_exact
#print axioms ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleProjection_surjective
#print axioms ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleRow
#print axioms ArithCoh.DRR.InsertionMaps.SmartTruncation.differential
#print axioms ArithCoh.DRR.InsertionMaps.SmartTruncation.exactTwoTerm

set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Smart truncation audit requires ordinary kernel checking"
  for name in [
    ``ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleInjection,
    ``ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleProjection,
    ``ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleInjection_injective,
    ``ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleRow_exact,
    ``ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleProjection_surjective,
    ``ArithCoh.DRR.InsertionMaps.SmartTruncation.cycleRow,
    ``ArithCoh.DRR.InsertionMaps.SmartTruncation.differential,
    ``ArithCoh.DRR.InsertionMaps.SmartTruncation.exactTwoTerm] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original smart truncation {name}: {axioms}"
