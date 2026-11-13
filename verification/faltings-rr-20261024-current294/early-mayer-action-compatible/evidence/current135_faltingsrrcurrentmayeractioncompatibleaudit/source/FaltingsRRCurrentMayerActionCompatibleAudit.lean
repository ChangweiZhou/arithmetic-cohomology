import RequestProject.SheafCohomology.MayerVietorisNaturalityActionCompatible
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [``ArithCoh.SheafCoh.H'map, ``ArithCoh.SheafCoh.H'map_apply, ``ArithCoh.SheafCoh.H'map_comp, ``ArithCoh.SheafCoh.H'map_id, ``ArithCoh.SheafCoh.H'map_add, ``ArithCoh.SheafCoh.H'map_zero, ``ArithCoh.SheafCoh.H2_union_subsingleton, ``ArithCoh.SheafCoh.H0_union_equiv_naturality, ``ArithCoh.SheafCoh.twoOpenD_naturality, ``ArithCoh.SheafCoh.cokerMap, ``ArithCoh.SheafCoh.cokerMap_mk, ``ArithCoh.SheafCoh.H1_union_equiv_δ, ``ArithCoh.SheafCoh.δ_naturality, ``ArithCoh.SheafCoh.H1_union_equiv_naturality] do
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
