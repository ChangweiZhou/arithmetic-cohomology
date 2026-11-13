import FaltingsRRActualArithmeticPointHelpers06

/-! Ordinary full-type and fatal transitive standard-axiom audit of the exact private helper owner.
The historical BaseChange14 source-snapshot exception remains recorded in the jobs. -/
set_option autoImplicit false
set_option maxErrors 1
set_option Elab.async false
set_option stderrAsMessages false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "The arithmetic point helper audit requires ordinary kernel checking"
  for originalName in [
    `ArithCoh.Faltings.RiemannRochConstruction.originalFiniteCoordinateCore,
    `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointH0Basis,
    `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointH1Basis,
    `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointABasis,
    `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointBBasis,
    `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointRank0,
    `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointRank1] do
    let name := Lean.mkPrivateNameCore `FaltingsRRActualArithmeticPointHelpers06 originalName
    let err ← IO.getStderr
    err.putStrLn s!"ARITHMETIC_POINT_HELPERS AUDIT TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"ARITHMETIC_POINT_HELPERS AUDIT TYPE RETURNED {name}"
    err.flush
    err.putStrLn s!"ARITHMETIC_POINT_HELPERS AUDIT AXIOMS BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    err.putStrLn s!"ARITHMETIC_POINT_HELPERS AUDIT AXIOMS RETURNED {name}"
    err.flush
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original arithmetic point helper {name}: {axioms}"
