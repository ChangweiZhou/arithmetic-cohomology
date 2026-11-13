import RequestProject.ProjectiveFiniteness.QuasicoherentCech

set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "The original quasicoherent Cech audit requires ordinary kernel checking"
  for name in [
    ``ArithCoh.ProjectiveFiniteness.projectiveCechClass,
    ``ArithCoh.ProjectiveFiniteness.projective_localizesOn_stdInter,
    ``ArithCoh.ProjectiveFiniteness.projective_Hq_stdInter_subsingleton,
    ``ArithCoh.ProjectiveFiniteness.projective_acyclic,
    ``ArithCoh.ProjectiveFiniteness.projective_cechClass_surjective,
    ``ArithCoh.ProjectiveFiniteness.projective_cechClass_eq_zero_iff,
    ``ArithCoh.ProjectiveFiniteness.projective_Hsucc_subsingleton_of_exactAt] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original quasicoherent Cech comparison {name}: {axioms}"
