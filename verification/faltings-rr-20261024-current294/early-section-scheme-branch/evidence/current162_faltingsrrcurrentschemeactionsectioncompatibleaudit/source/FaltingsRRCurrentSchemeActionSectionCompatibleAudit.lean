import RequestProject.BaseLinear.SchemeActionSectionCompatible
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [``ArithCoh.Curves.cechComplexR, ``ArithCoh.Curves.cechComplexR_H0_sheaf, ``ArithCoh.Curves.ΓR, ``ArithCoh.Curves.ΓR_smul_def, ``ArithCoh.Curves.RCoord0, ``ArithCoh.Curves.frameC0R] do
    let err ← IO.getStderr
    err.putStrLn s!"COMPATIBLE TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"COMPATIBLE TYPE RETURNED {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original compatible section-action owner"
