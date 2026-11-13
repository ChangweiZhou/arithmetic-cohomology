import FaltingsRROriginalQuotientH0Construction07Check
import Lean
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check `ArithCoh.Faltings.RiemannRochConstruction.supportH0Sections,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSupportTensorSections,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSupportComplexSections,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check `ArithCoh.Faltings.RiemannRochConstruction.originalModuleIso_inv_hom_top,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSupportCoefficientSections,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections,
    ``ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalQuotientH0] do
    unless (← Lean.getEnv).contains name do
      throwError "The exact original quotient-H0 declaration is missing: {name}"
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
