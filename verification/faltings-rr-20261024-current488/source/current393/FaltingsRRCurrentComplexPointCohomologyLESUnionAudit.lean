import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointCohomologyInsertion
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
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
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointH,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointLambda,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointClosed,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointRestrictionSheafMap,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointAbelianSequence,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointSequence_shortExact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointInclusion_comm,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointRestriction_comm,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointInclusion,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointRestriction,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointConnecting,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointConnecting_apply,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointInclusion_zero_injective,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointInclusion_restriction_exact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointRestriction_connecting_exact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointConnecting_inclusion_exact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointQuotient_H1_subsingleton,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointInclusion_one_surjective,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointQuotient_H0_finite,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointEvaluationImage,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointConnectingImage,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointFirstRow,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointMiddleRow,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointLastRow,
    ``ArithCoh.Archimedean.ComplexPointInsertion.complexPointCohomologyInsertion,
    ``ArithCoh.Archimedean.ComplexPointInsertion.complexPointCohomologyInsertion_tmul,
    ``ArithCoh.Archimedean.ComplexPointInsertion.complexModuleSpecΓ_smul_baseSec,
    ``ArithCoh.Archimedean.ComplexPointInsertion.geometricFibre_nonempty_linearEquiv,
    ``ArithCoh.Archimedean.ComplexPointInsertion.supportedH0PointFibre,
    ``ArithCoh.Archimedean.ComplexPointInsertion.supportedH0PointFibre_restriction,
    ``ArithCoh.Archimedean.ComplexPointInsertion.supportedH0PointFibre_finite,
    ``ArithCoh.Archimedean.ComplexPointInsertion.supportedH0PointFibre_finrank_one,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointQuotientH0FibreEquiv,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointQuotientH0FibreEquiv_restriction,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointQuotientDetFibreEquiv,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointTwist_H0_finite,
    ``ArithCoh.Archimedean.ComplexPointInsertion.pointTwist_H1_finite,
    ``ArithCoh.Archimedean.ComplexPointInsertion.complexPointGeometricInsertion,
    ``ArithCoh.Archimedean.ComplexPointInsertion.complexPointGeometricInsertion_tmul] do
    unless (← Lean.getEnv).contains name do
      throwError "The exact original complex-point declaration is missing: {name}"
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
      throwError "Unexpected axiom for {name}: {axioms}"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
