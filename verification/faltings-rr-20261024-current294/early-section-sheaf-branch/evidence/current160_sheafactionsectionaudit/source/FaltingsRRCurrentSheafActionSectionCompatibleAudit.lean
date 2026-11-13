import RequestProject.BaseLinear.SheafActionSectionCompatible
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [``ArithCoh.SheafCoh.RSec, ``ArithCoh.SheafCoh.RSec.smul_def, ``ArithCoh.SheafCoh.rres, ``ArithCoh.SheafCoh.rres_apply, ``ArithCoh.SheafCoh.RC0, ``ArithCoh.SheafCoh.RC1, ``ArithCoh.SheafCoh.RC2, ``ArithCoh.SheafCoh.cechD0R, ``ArithCoh.SheafCoh.cechD1R, ``ArithCoh.SheafCoh.RZ1, ``ArithCoh.SheafCoh.cechD0ZR, ``ArithCoh.SheafCoh.cechD0ZR_coe, ``ArithCoh.SheafCoh.cechD0ZR_restrictScalars, ``ArithCoh.SheafCoh.H'map_eq_cohomologyPresheafFunctor, ``ArithCoh.SheafCoh.RH_restrict, ``ArithCoh.SheafCoh.RH_restrict_apply, ``ArithCoh.SheafCoh.mayerVietoris_δR, ``ArithCoh.SheafCoh.mayerVietoris_δR_apply, ``ArithCoh.SheafCoh.twoOpenDR, ``ArithCoh.SheafCoh.mayerVietoris_H0_linearEquiv, ``ArithCoh.SheafCoh.mayerVietoris_H1_linearEquiv, ``ArithCoh.SheafCoh.cechH0_linearEquiv, ``ArithCoh.SheafCoh.cechH0_linearEquiv_symm_apply, ``ArithCoh.SheafCoh.cechH1RAddEquiv, ``ArithCoh.SheafCoh.cechH1RAddEquiv_mk, ``ArithCoh.SheafCoh.cechH1_linearEquiv, ``ArithCoh.SheafCoh.cechH1_linearEquiv_mk] do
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
