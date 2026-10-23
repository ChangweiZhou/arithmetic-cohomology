import RequestProject.PNCohomology.PNCover

/- Plain importing audit for the unchanged original module body. -/
#check @ArithCoh.PNCoh.Xprod
#check @ArithCoh.PNCoh.Xprod_mem
#check @ArithCoh.PNCoh.stdInter
#check @ArithCoh.PNCoh.stdInter_eq_basicOpen
#check @ArithCoh.PNCoh.isAffineOpen_stdInter
#check @ArithCoh.PNCoh.twistTrivialOn
#check @ArithCoh.PNCoh.PNTwist_localizesOn
#check @ArithCoh.PNCoh.PNTwist_Hq_stdInter_subsingleton
#check @ArithCoh.PNCoh.pnSys
#check @ArithCoh.PNCoh.pnSys_O
#check @ArithCoh.PNCoh.pnSys_empty
#check @ArithCoh.PNCoh.pnSys_cov
#check @ArithCoh.PNCoh.twistAbN
#check @ArithCoh.PNCoh.pn_acyclic
#check @ArithCoh.PNCoh.pnCechClass
#check @ArithCoh.PNCoh.pn_cechClass_surjective
#check @ArithCoh.PNCoh.pn_cechClass_eq_zero_iff
#check @ArithCoh.PNCoh.pn_Hsucc_subsingleton_of_exactAt
#print axioms ArithCoh.PNCoh.Xprod
#print axioms ArithCoh.PNCoh.Xprod_mem
#print axioms ArithCoh.PNCoh.stdInter
#print axioms ArithCoh.PNCoh.stdInter_eq_basicOpen
#print axioms ArithCoh.PNCoh.isAffineOpen_stdInter
#print axioms ArithCoh.PNCoh.twistTrivialOn
#print axioms ArithCoh.PNCoh.PNTwist_localizesOn
#print axioms ArithCoh.PNCoh.PNTwist_Hq_stdInter_subsingleton
#print axioms ArithCoh.PNCoh.pnSys
#print axioms ArithCoh.PNCoh.pnSys_O
#print axioms ArithCoh.PNCoh.pnSys_empty
#print axioms ArithCoh.PNCoh.pnSys_cov
#print axioms ArithCoh.PNCoh.twistAbN
#print axioms ArithCoh.PNCoh.pn_acyclic
#print axioms ArithCoh.PNCoh.pnCechClass
#print axioms ArithCoh.PNCoh.pn_cechClass_surjective
#print axioms ArithCoh.PNCoh.pn_cechClass_eq_zero_iff
#print axioms ArithCoh.PNCoh.pn_Hsucc_subsingleton_of_exactAt

set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original PNCover audit requires ordinary kernel checking"
  for name in [
    ``ArithCoh.PNCoh.Xprod,
    ``ArithCoh.PNCoh.Xprod_mem,
    ``ArithCoh.PNCoh.stdInter,
    ``ArithCoh.PNCoh.stdInter_eq_basicOpen,
    ``ArithCoh.PNCoh.isAffineOpen_stdInter,
    ``ArithCoh.PNCoh.twistTrivialOn,
    ``ArithCoh.PNCoh.PNTwist_localizesOn,
    ``ArithCoh.PNCoh.PNTwist_Hq_stdInter_subsingleton,
    ``ArithCoh.PNCoh.pnSys,
    ``ArithCoh.PNCoh.pnSys_O,
    ``ArithCoh.PNCoh.pnSys_empty,
    ``ArithCoh.PNCoh.pnSys_cov,
    ``ArithCoh.PNCoh.twistAbN,
    ``ArithCoh.PNCoh.pn_acyclic,
    ``ArithCoh.PNCoh.pnCechClass,
    ``ArithCoh.PNCoh.pn_cechClass_surjective,
    ``ArithCoh.PNCoh.pn_cechClass_eq_zero_iff,
    ``ArithCoh.PNCoh.pn_Hsucc_subsingleton_of_exactAt] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original PNCover {name}: {axioms}"
