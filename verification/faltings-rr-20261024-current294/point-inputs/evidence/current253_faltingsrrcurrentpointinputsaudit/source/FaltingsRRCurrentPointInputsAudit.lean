import FaltingsRRActualCompatiblePointContraction
import FaltingsRRActualArithmeticPointHelpers06
import FaltingsRRActualArithmeticPointMaps10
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
    ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.lineDegree_rewrite,
    ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.topLineVector_transport,
    ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.lineDegree_detLineMap,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticExteriorToPointLambda,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointLambdaEquiv,
    Lean.mkPrivateNameCore `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalFiniteCoordinateCore,
    Lean.mkPrivateNameCore `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointH0Basis,
    Lean.mkPrivateNameCore `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointH1Basis,
    Lean.mkPrivateNameCore `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointABasis,
    Lean.mkPrivateNameCore `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointBBasis,
    Lean.mkPrivateNameCore `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointRank0,
    Lean.mkPrivateNameCore `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointRank1] do
    unless (← Lean.getEnv).contains name do
      throwError "The exact original point-input declaration is missing: {name}"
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
