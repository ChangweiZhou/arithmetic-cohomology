import RequestProject.BaseLinear.OKModelRestrictionCompatible
import RequestProject.PNSerreDuality.SheafCechComplex
import RequestProject.PNSerreDuality.ConcentratedTerms
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [``ArithCoh.isTorsionFree_of_flat_dedekind, ``ArithCoh.isTorsionFree_of_injective, ``ArithCoh.Curves.flat_ΓR_of_flat, ``ArithCoh.Curves.isTorsionFree_ΓR_of_flat, ``ArithCoh.Curves.cechComplexR_H0_torsionFree] do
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
