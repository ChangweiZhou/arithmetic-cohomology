import FaltingsRRActualCompatibleProductCohomology

/-! Full original exported type and fatal transitive standard-axiom audit.
No new mathematical declaration or source changes. -/
set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "The original product audit requires ordinary kernel checking"
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleProductCochainEquiv,
    ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleProductH0,
    ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleProductH1,
    ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleProduct_inl,
    ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleProduct_snd] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original compatible product declaration {name}: {axioms}"
