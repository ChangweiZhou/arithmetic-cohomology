import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionSetup
import RequestProject.Archimedean.ComplexPointInsertion.ConnectingNaturality
import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapConnecting
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorTransportNormalization
import RequestProject.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import Lean

/-!
CHECKED COMPONENT SOURCE. One plain importing coherent-union audit of the five
original-identity sequence-naturality providers. The ordinary current436
importing run passed against the exact checked provider artifacts. This does not
establish a final insertion endpoint.

The explicit list contains all 83 named source declarations: Setup 70,
ConnectingNaturality 1, ActualSwapConnecting 2, ExteriorTransportNormalization 4,
and SequenceInsertionNaturality 6. The one named local instance, PointPair.pointClosed,
is a public constant in Setup's @[expose] public section; its instance attribute
is local. There are no private declarations and no explicit reassoc attributes,
so there are zero generated reassoc targets. Anonymous proof-local instances are
not separately named source declarations. No guessed private .0 names are used;
a private target, if present, would require Lean.mkPrivateNameCore with the exact
original module and namespace-qualified source name.

The four current Faltings endpoint modules are imported together with these five
providers as union-context checks, not added provider inventories. No declaration
or proof body is copied or replaced, and no new mathematical assumption is added.

Frozen original provider SHA-256 values:
RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionSetup:
  8cd2a99641362257a9c28ef90db075b504de18fffe13e0780eee1d25becb7119
RequestProject.Archimedean.ComplexPointInsertion.ConnectingNaturality:
  a4487f5c7856933cb5793409db3f09dfde3f19f2d95ed74bb9866b7dfdaad56b
RequestProject.Archimedean.ComplexPointInsertion.ActualSwapConnecting:
  b8abc56ddb76150fa44058a931dfc97c38158c454b6572bf9d09478536ad8afc
RequestProject.Archimedean.ComplexPointInsertion.ExteriorTransportNormalization:
  6a867f3b1dd0d8cced27d157db3a2e801715737ae93cc393ce4bd092aa1c3456
RequestProject.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality:
  66b58bbbc76e3ac9d7e45808a6f3cffa0d7f5854c1760c9accaf5227a842ab3c

Each target must exist under its exact original identity. Its full type is
printed, then its transitive axioms must lie in {propext, Classical.choice,
Quot.sound}; every other axiom is fatal. Ordinary kernel checking is mandatory.
Success establishes only these importing type/axiom gates in the supplied
environment, not a metric identification or the final horizontal increment.
-/

set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
open Lean Elab Command

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required for the sequence-naturality coherent-union audit"
  let err ← IO.getStderr
  err.putStrLn "SEQUENCE_NATURALITY COHERENT UNION IMPORTS RETURNED; BEGIN 83 ORIGINAL TARGET GATES"
  err.flush
  for name in [
    -- RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionSetup: 70 named declarations.
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.moduleMap_comp,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.seqF,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.seqG,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.seqδ,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.seqδ_apply,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.seqF_zero_injective,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.seqFG_exact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.seqGδ_exact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.seqδF_exact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.seqF_one_surjective,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.seqH1_subsingleton,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.seqG_zero_surjective,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.seqH0Row,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.seqH0_finite,
    -- Named local instance, public constant in the original public section.
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.pointClosed,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.middle,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.source,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.first,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.second,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.Q1,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.Q2,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.QT,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.S1,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.S2,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.ST,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.first_shortExact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.second_shortExact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.total_shortExact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.SQ,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.quotient_shortExact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.pairBase,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.firstInclusion,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.secondInclusion,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.firstProjection,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.secondProjection,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.δ1,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.δ2,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.totalInclusion,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.totalProjection,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.δT,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.totalInclusion_eq_comp,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.δT_apply,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.total_zero_injective,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.total_FG_exact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.total_Gδ_exact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.total_δF_exact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.Q1_H1_subsingleton,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.Q2_H1_subsingleton,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.QT_H1_subsingleton,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.total_one_surjective,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.Q1_H0_finite,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.Q2_H0_finite,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.QT_H0_finite,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.quotientH0Row,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.quotient_first_square,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.quotient_second_square,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.connecting_first_square,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.connecting_second_square,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.row_quotient_first_square,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.row_quotient_second_square,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.row_connecting_first_square,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.row_connecting_second_square,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.middle_H0_finite,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.middle_H1_finite,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.source_H0_finite,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.source_H1_finite,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.total_composite_FG_exact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.total_composite_δF_exact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.totalInsertion,
    ``ArithCoh.Archimedean.ComplexPointInsertion.PointPair.quotientExterior,
    -- RequestProject.Archimedean.ComplexPointInsertion.ConnectingNaturality: 1 named declarations.
    ``ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapConnecting.connecting_natural,
    -- RequestProject.Archimedean.ComplexPointInsertion.ActualSwapConnecting: 2 named declarations.
    ``ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapConnecting.total_shortExact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapConnecting.swap_connecting,
    -- RequestProject.Archimedean.ComplexPointInsertion.ExteriorTransportNormalization: 4 named declarations.
    ``ArithCoh.Archimedean.ComplexPointInsertion.topExteriorTransport_refl,
    ``ArithCoh.Archimedean.ComplexPointInsertion.cohomologyExteriorTransport_refl,
    ``ArithCoh.Archimedean.ComplexPointInsertion.detLineMap_degreeTransport,
    ``ArithCoh.Archimedean.ComplexPointInsertion.cohomologyExteriorTransport_eq_determinantEquiv,
    -- RequestProject.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality: 6 named declarations.
    ``ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality.sequenceImageInsertion,
    ``ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality.firstDeterminantTransport,
    ``ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality.middleDeterminantTransport,
    ``ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality.quotientExteriorTransport,
    ``ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality.sequenceImageInsertionNaturalityRaw,
    ``ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality.sequenceImageInsertion_naturality
  ] do
    unless (← Lean.getEnv).contains name do
      throwError "The exact original sequence-naturality declaration is missing: {name}"
    err.putStrLn s!"SEQUENCE_NATURALITY TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"SEQUENCE_NATURALITY TYPE RETURNED {name}"
    err.flush
    err.putStrLn s!"SEQUENCE_NATURALITY AXIOMS BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in the original sequence-naturality declaration {name}: {axioms}"
    err.putStrLn s!"SEQUENCE_NATURALITY AXIOMS RETURNED {name}"
    err.flush
  err.putStrLn "SEQUENCE_NATURALITY ALL 83 ORIGINAL TARGET GATES RETURNED; NO FINAL HORIZONTAL INCREMENT CLAIM"
  err.flush
