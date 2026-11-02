import FaltingsOriginalConeBlock
import Lean
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.originalConeBlockReverse,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeBlockReverse_apply,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeBlockReverse_determinant,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeOffDiagonal,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeBlockEquiv,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeBlockEquiv_apply,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeBlockEquiv_determinant,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalCone_normalization_sign] do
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
