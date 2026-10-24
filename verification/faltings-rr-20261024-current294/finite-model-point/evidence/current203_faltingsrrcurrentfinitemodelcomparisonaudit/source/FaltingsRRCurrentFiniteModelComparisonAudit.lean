import FaltingsRRActualFinitePointModelComparison

/-! Mandatory full-type and fatal transitive axiom gate for this current-source endpoint.
This audit does not reuse or assert the existence of any historical artifact. -/
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "The determinant endpoint requires ordinary kernel checking"
  for name in [
    (Lean.Name.appendCore (.num `_private.FaltingsRRActualFinitePointModelComparison 0) `ArithCoh.Faltings.RiemannRochConstruction.originalModelH0_comparison),
    (Lean.Name.appendCore (.num `_private.FaltingsRRActualFinitePointModelComparison 0) `ArithCoh.Faltings.RiemannRochConstruction.originalModelH1_comparison),
    `ArithCoh.Faltings.RiemannRochConstruction.originalRRFiniteModelPointH0_comparison,
    `ArithCoh.Faltings.RiemannRochConstruction.originalRRFiniteModelPointH1_comparison] do
    let err ← IO.getStderr
    err.putStrLn s!"HORIZONTAL_ENDPOINT AUDIT TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"HORIZONTAL_ENDPOINT AUDIT TYPE RETURNED {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in determinant endpoint {name}: {axioms}"
