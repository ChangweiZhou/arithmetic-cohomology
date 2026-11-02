import FaltingsRRActualArithmeticQuotientPoint

set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original arithmetic quotient point requires ordinary kernel checking"
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticQuotientPointH0,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticQuotientPointExterior,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticQuotientPointH0_pullback,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticQuotientPoint_basis,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticQuotientPointExterior_tmul] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original arithmetic quotient point {name}: {axioms}"
