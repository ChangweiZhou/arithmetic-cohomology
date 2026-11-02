import FaltingsRRActualCompatibleDoubleBaseChange

/-! Plain full-type and fatal transitive standard-axiom audit. -/
set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "The original double base-change audit requires ordinary kernel checking"
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH0,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH1,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH0_tmul,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH1_mk_tmul,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH0_naturality,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH1_naturality] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original double base-change {name}: {axioms}"
