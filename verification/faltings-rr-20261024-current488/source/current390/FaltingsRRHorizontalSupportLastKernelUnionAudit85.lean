import FaltingsRRActualCompatibleArithmeticRow
import FaltingsPrimeHorizontalSupportAttachment
import RequestProject.Faltings.OriginalInsertionLastKernel
import Lean

/-! Completed current390 validation audit. Historical
acceptance is not relied upon. The selected source snapshots are unchanged.
Every declared endpoint, local-instance declaration and generated reassociation
endpoint is looked up by its exact name and audited with ordinary kernel
checking enabled. Private names use the tested Lean.mkPrivateNameCore API. -/
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
open Lean Elab Command

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalActualSupportIso,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalActualSupportIso_first,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalActualSupportIso_first_assoc,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalActualSupportIso_map,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalActualSupportIso_map_assoc,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalActualSupportIso_inclusion,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalActualSupportIso_inclusion_assoc,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalComplexInclusion_closed,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualSupportGenericField,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualSupportGenericFinite,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualSupportGenericSeparable,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOriginalPoint_injective,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalActualSupport_component,
    ``ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalActualSupport_component_assoc,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalLastH1Arrow,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionLastKernel `ArithCoh.Faltings.RiemannRochConstruction.originalLastH1_exact,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionLastKernel `ArithCoh.Faltings.RiemannRochConstruction.originalLastH1_surjective,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalLastTorA,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalLastTorB,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalLastAf,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalLastBf,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalLastFreeConnecting,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalLastS,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalLastFreeArrow,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalLastFreeArrow_mk,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionLastKernel `ArithCoh.Faltings.RiemannRochConstruction.originalLastFreeArrow_surjective,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionLastKernel `ArithCoh.Faltings.RiemannRochConstruction.originalLastFreeArrow_connecting,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalLastFreeArrow_ker,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalLastSQuotientEquiv ] do
    unless (← Lean.getEnv).contains name do
      throwError "The exact original support/last-kernel declaration is missing: {name}"
    let err ← IO.getStderr
    err.putStrLn s!"TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"TYPE RETURNED {name}"
    err.flush
    err.putStrLn s!"AXIOMS BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
  let err ← IO.getStderr
  err.putStrLn "AUDIT83 ALL 29 DECLARATIONS RETURNED"
  err.flush
