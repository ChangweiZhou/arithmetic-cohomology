import RequestProject.SerreLambda.IntegralTwoTermDeterminantTransportData
import Lean
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [``ArithCoh.SerreLambda.coneCriterion,
      ``ArithCoh.SerreLambda.IntegralConeSection,
      ``ArithCoh.SerreLambda.chooseIntegralConeSection,
      ``ArithCoh.SerreLambda.integralConeSplit,
      ``ArithCoh.SerreLambda.integralConeSplit_apply,
      ``ArithCoh.SerreLambda.orderedIntegralConeSplit,
      ``ArithCoh.SerreLambda.coneRankEquality,
      ``ArithCoh.SerreLambda.integralConeScalar,
      ``ArithCoh.SerreLambda.integralConeScalar_ne_zero,
      ``ArithCoh.SerreLambda.integralConeScalar_lattices,
      ``ArithCoh.SerreLambda.integralTwoTermDeterminantTransport,
      ``ArithCoh.SerreLambda.twoTermDetTransport] do
    let err ← IO.getStderr
    err.putStrLn s!"TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"TYPE RETURNED {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
