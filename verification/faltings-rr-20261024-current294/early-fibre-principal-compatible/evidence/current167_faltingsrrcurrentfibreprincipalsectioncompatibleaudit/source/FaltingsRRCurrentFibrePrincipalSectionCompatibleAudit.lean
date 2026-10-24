import RequestProject.SerreLambda.FibrePrincipalCoverSectionCompatible
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [``ArithCoh.SerreLambda.exists_affine_pair_covering_range, ``ArithCoh.SerreLambda.projectiveCurve_fibre_affine_pair, ``ArithCoh.SerreLambda.exists_principal_basicOpen_le_affine_pair] do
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
