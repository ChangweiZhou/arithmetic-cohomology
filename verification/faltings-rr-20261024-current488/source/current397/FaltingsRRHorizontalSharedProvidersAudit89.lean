import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionCore
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorFiveTermNaturality
import FaltingsImageInsertionDensity
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/-!
CHECKED COMPONENT SOURCE. Combined original-identity provider audit.

Exactly three provider declaration inventories are audited: 55 explicit named
public declarations plus two reassoc theorems supplied by explicit attributes.
The exact files contain no private declarations or named local instances.
Consequently no fabricated private-name spelling occurs. If private names were
present, their only supported construction would be Lean.mkPrivateNameCore with
the original provider module and namespace-qualified source declaration name.

The actual current ArithmeticRow and canonical PointFrames are imported into
the same environment as the three providers. They are import-context checks,
not extra provider inventories. There are no copied provider declarations and
no replacement namespace, owner family, proof, or axiom in this audit.

This file follows the tested FaltingsRRCurrentPointInputsAudit command pattern.
The ordinary current397 run passed against the exact coherent original-identity
overlay. Its completed receipt, input hashes and fatal-gate evidence bind these
checks to the selected providers.
-/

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
    ``ArithCoh.Archimedean.ComplexPointInsertion.exists_connecting_compatible_section,
    ``ArithCoh.Archimedean.ComplexPointInsertion.connecting_split_apply,
    ``ArithCoh.Archimedean.ComplexPointInsertion.evaluationImageInjection,
    ``ArithCoh.Archimedean.ComplexPointInsertion.evaluationImageProjection,
    ``ArithCoh.Archimedean.ComplexPointInsertion.evaluationImageRow,
    ``ArithCoh.Archimedean.ComplexPointInsertion.connectingImageInjection,
    ``ArithCoh.Archimedean.ComplexPointInsertion.connectingImageProjection,
    ``ArithCoh.Archimedean.ComplexPointInsertion.connectingImageRow,
    ``ArithCoh.Archimedean.ComplexPointInsertion.fiveTermExterior_transitivity_generators,
    ``ArithCoh.Archimedean.ComplexPointInsertion.fiveTermExterior_transitivity,
    ``ArithCoh.Archimedean.ComplexPointInsertion.evaluationImageSection,
    ``ArithCoh.Archimedean.ComplexPointInsertion.connectingImageSection,
    ``ArithCoh.Archimedean.ComplexPointInsertion.totalMiddleImageSection,
    ``ArithCoh.Archimedean.ComplexPointInsertion.totalMiddleImageSection_split,
    ``ArithCoh.Archimedean.ComplexPointInsertion.middleImage_split_square,
    ``ArithCoh.Archimedean.ComplexPointInsertion.evaluationImage_filtration,
    ``ArithCoh.Archimedean.ComplexPointInsertion.connectingImage_filtration,
    ``ArithCoh.Archimedean.ComplexPointInsertion.topExteriorEvaluation_eq_acyclic,
    ``ArithCoh.Archimedean.ComplexPointInsertion.imageFiveTermInsertion,
    ``ArithCoh.Archimedean.ComplexPointInsertion.finiteImageInsertion_transitivity,
    ``ArithCoh.Archimedean.ComplexPointInsertion.evaluationImage_finrank_eq_connectingKernel,
    ``ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel.cokernelSequence_shortExact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel.filtration,
    ``ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel.filtration_shortExact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel.extConnecting_natural,
    ``ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel.cokernelIsoOriginal,
    ``ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel.cokernelIsoOriginal_π,
    ``ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel.cokernelIsoOriginal_π_assoc,
    ``ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel.cokernelIsoOriginal_inv_π,
    ``ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel.cokernelIsoOriginal_inv_π_assoc,
    ``ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel.mapped_extConnecting_natural,
    ``ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel.supportedFiltration,
    ``ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel.supportedFiltrationIso,
    ``ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel.supportedFiltration_shortExact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel.supportedTotal_shortExact,
    ``ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel.firstOriginalToTotal,
    ``ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel.totalToSecondOriginal,
    ``ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel.supported_first_connecting_square,
    ``ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel.supported_second_connecting_square,
    ``ArithCoh.Archimedean.ComplexPointInsertion.cohomologyExteriorTransport,
    ``ArithCoh.Archimedean.ComplexPointInsertion.cohomologyExteriorTransport_tmul,
    ``ArithCoh.Archimedean.ComplexPointInsertion.fiveTermExteriorMap_naturality,
    ``ArithCoh.Archimedean.ComplexPointInsertion.map_range_eq_of_square,
    ``ArithCoh.Archimedean.ComplexPointInsertion.rangeEquivOfSquare,
    ``ArithCoh.Archimedean.ComplexPointInsertion.rangeEquivOfSquare_val,
    ``ArithCoh.Archimedean.ComplexPointInsertion.imageFiveTermInsertion_naturality,
    ``ArithCoh.Faltings.RiemannRochConstruction.imageRowDeterminantScalar,
    ``ArithCoh.Faltings.RiemannRochConstruction.imageRowDeterminantScalar_smul,
    ``ArithCoh.Faltings.RiemannRochConstruction.imageRowDeterminantScalar_ne_zero,
    ``ArithCoh.Faltings.RiemannRochConstruction.imageFiveTermInsertion_basis_mul,
    ``ArithCoh.Faltings.RiemannRochConstruction.imageFiveTermInsertion_basis,
    ``ArithCoh.Faltings.RiemannRochConstruction.imageFiveTermInsertion_basis_coordinate,
    ``ArithCoh.Faltings.RiemannRochConstruction.imageFiveTermInsertion_basis_coordinate_norm,
    ``ArithCoh.Faltings.RiemannRochConstruction.imageFiveTermInsertionScalar,
    ``ArithCoh.Faltings.RiemannRochConstruction.imageFiveTermInsertionScalar_ne_zero,
    ``ArithCoh.Faltings.RiemannRochConstruction.imageFiveTermInsertion_scalar_generator,
    ``ArithCoh.Faltings.RiemannRochConstruction.imageFiveTermInsertionScalar_eq_basis
  ] do
    unless (← Lean.getEnv).contains name do
      throwError "The exact original shared-provider declaration is missing: {name}"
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
