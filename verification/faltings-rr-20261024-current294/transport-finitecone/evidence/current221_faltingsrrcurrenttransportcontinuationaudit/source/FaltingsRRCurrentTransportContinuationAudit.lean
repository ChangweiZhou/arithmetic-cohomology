import RequestProject.SerreLambda.IntegralTwoTermDeterminantTransport
import Lean
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [``ArithCoh.SerreLambda.integralConeSplit_out,
      ``ArithCoh.SerreLambda.integralConeSplit_symm_snd,
      ``ArithCoh.SerreLambda.integralConeSectionChange,
      ``ArithCoh.SerreLambda.integralConeSplit_change,
      ``ArithCoh.SerreLambda.orderedIntegralConeSplit_change,
      ``ArithCoh.SerreLambda.identityConeSection,
      ``ArithCoh.SerreLambda.orderedIntegralConeSplit_id_apply,
      ``ArithCoh.SerreLambda.homotopyMiddleEquiv,
      ``ArithCoh.SerreLambda.homotopyMiddle_coneOut,
      ``ArithCoh.SerreLambda.homotopyMiddle_coneIn,
      ``ArithCoh.SerreLambda.homotopyConeSection,
      ``ArithCoh.SerreLambda.integralConeSplit_homotopy,
      ``ArithCoh.SerreLambda.orderedIntegralConeSplit_homotopy,
      ``ArithCoh.SerreLambda.integralConeDeterminantEquiv,
      ``ArithCoh.SerreLambda.integralConeDeterminantEquiv_apply,
      ``ArithCoh.SerreLambda.integralConeScalar_section_independent,
      ``ArithCoh.SerreLambda.genericOrderedCone_id,
      ``ArithCoh.SerreLambda.integralConeScalar_id,
      ``ArithCoh.SerreLambda.integralConeScalar_homotopy,
      ``ArithCoh.SerreLambda.integralTwoTermDeterminantTransport_section_independent,
      ``ArithCoh.SerreLambda.integralTwoTermDeterminantTransport_id,
      ``ArithCoh.SerreLambda.integralTwoTermDeterminantTransport_homotopy,
      ``ArithCoh.SerreLambda.rankOneContractibleEquiv,
      ``ArithCoh.SerreLambda.rankOneProjectionSection,
      ``ArithCoh.SerreLambda.rankOneInclusionSection,
      ``ArithCoh.SerreLambda.rankOneProjectionSplit_apply,
      ``ArithCoh.SerreLambda.rankOneInclusionSplit_apply,
      ``ArithCoh.SerreLambda.rankOne_raw_identity_sign,
      ``ArithCoh.SerreLambda.rankOneRightBasis,
      ``ArithCoh.SerreLambda.rankOneLeftBasis,
      ``ArithCoh.SerreLambda.rankOne_projection_scalar,
      ``ArithCoh.SerreLambda.rankOne_inclusion_scalar,
      ``ArithCoh.SerreLambda.rankOne_projection_normalized,
      ``ArithCoh.SerreLambda.rankOne_inclusion_normalized] do
    let err ← IO.getStderr
    err.putStrLn s!"TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"TYPE RETURNED {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
