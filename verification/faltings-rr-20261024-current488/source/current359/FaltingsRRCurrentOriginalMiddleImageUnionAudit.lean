import RequestProject.Faltings.OriginalInsertionMiddleMixedImage
import RequestProject.DRR.Divisor.CurveInsertionMaps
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
    ``ArithCoh.DRR.Divisor.H0_projective,
    ``ArithCoh.SheafCoh.extConnR,
    ``ArithCoh.SheafCoh.range_H'mapR_g_eq_ker_extConnR,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImage `ArithCoh.Faltings.RiemannRochConstruction.actualMiddleSequence_exact,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImage `ArithCoh.Faltings.RiemannRochConstruction.actualMiddleInclusion_comm,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImage `ArithCoh.Faltings.RiemannRochConstruction.actualMiddleConnecting,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImage `ArithCoh.Faltings.RiemannRochConstruction.actualMiddle_restriction_connecting_exact,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImage `ArithCoh.Faltings.RiemannRochConstruction.actualMiddleQ_finite,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImage `ArithCoh.Faltings.RiemannRochConstruction.actualMiddleQ_projective,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImage `ArithCoh.Faltings.RiemannRochConstruction.originalMiddle_actual_mixed_lattice_image,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImage `ArithCoh.Faltings.RiemannRochConstruction.originalMiddle_actual_matrix_jacobian] do
    unless (← Lean.getEnv).contains name do
      throwError "The exact original middle-row declaration is missing: {name}"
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
