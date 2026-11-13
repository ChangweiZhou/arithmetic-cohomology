import RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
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
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalInsertionAbelianSequence,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalInsertionRestriction_comm,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalInsertionRestriction,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalInsertionJsat,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleQ,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleKfree,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleQ_finite,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleQ_projective,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleIntegralSplit,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleGenericSplit,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddle_generic_lattices,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleJrank,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleKrank,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleJbasis,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleKbasis,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleQbasis,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddle_rank,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleProductBasis,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleMatrix,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleMixedJ,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleMixedK,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleMixedQ,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleMixedConcat,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleMixedSplit,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleMixedConcat_integral,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddleMixedSplit_integral,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddle_mixed_lattice_image,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic `ArithCoh.Faltings.RiemannRochConstruction.originalMiddle_matrix_jacobian] do
    unless (← Lean.getEnv).contains name do
      throwError "The exact original middle defining declaration is missing: {name}"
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
