import RequestProject.BaseLinear.CechNaturalityActionCompatible
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [``ArithCoh.SheafCoh.extClass_naturality, ``ArithCoh.SheafCoh.connectingSections_naturality, ``ArithCoh.SheafCoh.sectionsG_naturality_mem, ``ArithCoh.SheafCoh.cokerSectionsMap, ``ArithCoh.SheafCoh.H1_equiv_coker_sections_naturality, ``ArithCoh.SheafCoh.cechMap1_mem_cechZ1, ``ArithCoh.SheafCoh.cechZ1Map, ``ArithCoh.SheafCoh.cechZ1Map_cechD0Z, ``ArithCoh.SheafCoh.cechH1Map, ``ArithCoh.SheafCoh.cechH1Map_mk, ``ArithCoh.SheafCoh.cechH0Map, ``ArithCoh.SheafCoh.cechH0_equiv_sheafH0_naturality, ``ArithCoh.SheafCoh.IsCechLift.map, ``ArithCoh.SheafCoh.injPresMap, ``ArithCoh.SheafCoh.cechH1_equiv_sheafH1_naturality] do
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
      throwError "Unexpected axiom in compatible original naturality"
