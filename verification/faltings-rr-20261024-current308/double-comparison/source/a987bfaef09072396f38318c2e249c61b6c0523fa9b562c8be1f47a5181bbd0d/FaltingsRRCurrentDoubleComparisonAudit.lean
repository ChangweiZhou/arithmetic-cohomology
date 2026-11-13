import FaltingsRRActualCompatibleDoubleBaseChange
import FaltingsRRActualCompatibleDoubleReadbacks

/- Mandatory importing full-type and fatal transitive axiom audit.
Run only after both unchanged ordinary current primaries produce artifacts. -/
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "The original double comparison requires ordinary kernel checking"
  for name in [
    `ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH0,
    `ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH1,
    `ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH0_tmul,
    `ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH1_mk_tmul,
    `ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH0_naturality,
    `ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH1_naturality,
    `ArithCoh.Faltings.RiemannRochConstruction.originalDoubleCancel_natural,
    `ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH0_subtype,
    `ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH1_mk] do
    unless (← Lean.getEnv).contains name do
      throwError "Missing original double comparison declaration {name}"
    let err ← IO.getStderr
    err.putStrLn s!"HORIZONTAL_DOUBLE AUDIT TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"HORIZONTAL_DOUBLE AUDIT TYPE RETURNED {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original double comparison {name}: {axioms}"
    err.putStrLn s!"HORIZONTAL_DOUBLE AUDIT AXIOMS RETURNED {name}"
    err.flush
