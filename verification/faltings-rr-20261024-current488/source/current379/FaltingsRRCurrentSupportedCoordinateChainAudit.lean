import RequestProject.Faltings.OriginalSupportedQuotientDeterminantCoordinates
import RequestProject.Faltings.OriginalSupportedUnitH0
import RequestProject.Faltings.OriginalSupportedUnitDeterminantCoordinates
import RequestProject.Faltings.OriginalSupportedNormLineCoordinates
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/-! New current validation only. This plain importing audit enumerates all 30
original named declarations in the five selected owners, including all eight
private declarations through their exact original module/user names.
The current379 ordinary importing audit passed. No historical acceptance is inherited.
The separate original quotient consumer audit is intentionally not duplicated. -/
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [
    -- RequestProject.Faltings.OriginalSupportedQuotientDeterminantCoordinates
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalSupportedQuotientDeterminantCoordinates `ArithCoh.Faltings.RiemannRochConstruction.originalSupportedRestrictionH0,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedQuotientEquiv,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalSupportedQuotientDeterminantCoordinates `ArithCoh.Faltings.RiemannRochConstruction.originalSupportedQ_finite,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalSupportedQuotientDeterminantCoordinates `ArithCoh.Faltings.RiemannRochConstruction.originalSupportedH0_finite,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedQDetData,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedCanonicalDetData,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalSupportedQuotientDeterminantCoordinates `ArithCoh.Faltings.RiemannRochConstruction.originalSupportedGenericEquiv,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalSupportedQuotientDeterminantCoordinates `ArithCoh.Faltings.RiemannRochConstruction.originalSupported_rank,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedBasisChangeScalar,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedBasisChangeScalar_ne_zero,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedCanonicalDetData_lattice,
    -- RequestProject.Faltings.OriginalSupportedUnitH0
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedPullbackUnitH0Equiv,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedUnitQuotientEquiv,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedUnitH0_finite,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedUnitDetData,
    -- RequestProject.Faltings.OriginalSupportedUnitDeterminantCoordinates
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalSupportedUnitDeterminantCoordinates `ArithCoh.Faltings.RiemannRochConstruction.originalSupportedUnitLine,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedUnitQDetData,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalSupportedUnitDeterminantCoordinates `ArithCoh.Faltings.RiemannRochConstruction.originalSupportedUnitGenericEquiv,
    Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalSupportedUnitDeterminantCoordinates `ArithCoh.Faltings.RiemannRochConstruction.originalSupportedUnit_rank,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedUnitBasisChangeScalar,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedUnitBasisChangeScalar_ne_zero,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedUnitDetData_lattice,
    -- RequestProject.Faltings.OriginalSupportedNormLineCoordinates
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedNormLineCanonicalLattice,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedNormLineQuotientLattice,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedNormLineBasisChangeScalar,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedNormLineCanonicalLattice_eq,
    -- FaltingsOriginalRestrictionCanonicalPointFrames
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedCanonicalPointScalarExtension,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedUnitPointScalarExtension,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedCanonicalPointBasis,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalSupportedUnitPointBasis] do
    unless (← Lean.getEnv).contains name do
      throwError "The exact original supported-coordinate declaration is missing: {name}"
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
      throwError "Unexpected axiom in {name}: {axioms}"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
