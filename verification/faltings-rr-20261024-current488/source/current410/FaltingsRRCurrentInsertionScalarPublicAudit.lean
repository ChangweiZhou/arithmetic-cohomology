import RequestProject.DRR.InsertionMaps.ExactRow
import RequestProject.DRR.InsertionMaps.ExtensionModelQuasiIso
import RequestProject.DRR.InsertionMaps.Tensor
import RequestProject.DRR.InsertionMaps.BaseChange
import RequestProject.DRR.InsertionMaps.ExtensionDeterminant
import RequestProject.DRR.InsertionMaps.ExtensionKernelComparison
import RequestProject.DRR.InsertionMaps.TermIsomorphism
import RequestProject.DRR.InsertionMaps.ExtensionLiftComparison
import RequestProject.DRR.InsertionMaps.ExtensionSequence
import RequestProject.DRR.InsertionMaps.TwoTerm
import RequestProject.SerreLambda.IntegralModelDeterminant
import FaltingsRRActualCompatibleScalarExtension
import FaltingsRRActualCompatibleScalarFrames
import RequestProject.DRR.InsertionMaps.ExtensionKernelCoordinates
import FaltingsRRActualCompatibleQuotientCoordinate
import RequestProject.DRR.InsertionMaps.ExtensionKernelCone
import RequestProject.DRR.InsertionMaps.ExtensionModel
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
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.square_i_apply,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.square_q_apply,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.quotientCycle,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.ambientExtension_boundary,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.toMiddle_H0_injective,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.toMiddle_H0_surjective,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.toMiddle_H1_injective,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.toMiddle_H1_surjective,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.toMiddle_isQuasiIso,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.middleModel,
      ``ArithCoh.DRR.InsertionMaps.latticeCongr,
      ``ArithCoh.DRR.InsertionMaps.lambdaLineCongr,
      ``ArithCoh.DRR.InsertionMaps.lambdaLineCongr_coordinate,
      ``ArithCoh.DRR.InsertionMaps.tensorLambda_latticeEquality,
      ``ArithCoh.DRR.InsertionMaps.tensorLambdaCoordinates,
      ``ArithCoh.DRR.InsertionMaps.tensorLambdaCoordinates_tmul,
      ``ArithCoh.DRR.InsertionMaps.tensorLambda,
      ``ArithCoh.DRR.InsertionMaps.tensorLambda_coordinate,
      ``ArithCoh.DRR.InsertionMaps.gradedTensorLambda,
      ``ArithCoh.DRR.InsertionMaps.gradedTensorLambda_coordinate,
      ``ArithCoh.DRR.InsertionMaps.gradedSign_assoc,
      ``ArithCoh.DRR.InsertionMaps.leftTensorAssoc,
      ``ArithCoh.DRR.InsertionMaps.rightTensorAssoc,
      ``ArithCoh.DRR.InsertionMaps.leftTensorAssoc_coordinate,
      ``ArithCoh.DRR.InsertionMaps.rightTensorAssoc_coordinate,
      ``ArithCoh.DRR.InsertionMaps.gradedTensorLambda_assoc,
      ``ArithCoh.DRR.InsertionMaps.extensionInsertion,
      ``ArithCoh.DRR.InsertionMaps.insertionSourceCoordinate,
      ``ArithCoh.DRR.InsertionMaps.insertionSourceCoordinate_tmul,
      ``ArithCoh.DRR.InsertionMaps.extensionInsertion_square,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.concentrated_inverse_coordinate,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.compatibleInsertion,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.compatibleInsertion_coordinate,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.insertionToModel,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.insertionToModel_eq_of_comparison,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.insertionToModel_targetChange,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.correction_exists,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.correction,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.correction_d,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.correction_ambient,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.comparison,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.comparison_apply,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.comparison_injection,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.comparison_projection,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.augmentationHomotopy,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.comparison_isQuasiIso,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.modelComparison,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.modelComparison_isQuasiIso,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.modelAugmentationHomotopy,
      ``ArithCoh.DRR.InsertionMaps.termIsoHom,
      ``ArithCoh.DRR.InsertionMaps.termIsoHom_isQuasiIso,
      ``ArithCoh.DRR.InsertionMaps.termIsoConeSection,
      ``ArithCoh.DRR.InsertionMaps.termIsoCone_apply,
      ``ArithCoh.DRR.InsertionMaps.termIsoCone_factor,
      ``ArithCoh.DRR.InsertionMaps.determinantScalar_same_basis,
      ``ArithCoh.DRR.InsertionMaps.baseChange_upperShear_det,
      ``ArithCoh.DRR.InsertionMaps.termIsoCone_generic_identityOne,
      ``ArithCoh.DRR.InsertionMaps.termIsoConeScalar_identityOne,
      ``ArithCoh.DRR.InsertionMaps.termIsoDetTransport_identityOne,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.chosenLift,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.differential,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.differential_apply,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.toMiddle,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.correction_exists,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.correction,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.correction_d,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.correction_ambient,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.comparison,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.comparison_isQuasiIso,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.comparison_augmentation,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.comparison_projection,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.comparison_injection,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.finiteSequence,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.toMiddle_isQuasiIso,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.middleModel,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.middleModel_chosen,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.connecting_eq_ambientExtension,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.finiteExtension_connecting,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.quotientDifferential,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.finiteRow0,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.finiteRow1,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.finiteSequence,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.finiteInjection,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.finiteProjection,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.ambientInjection,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.ambientProjection,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.quotientToAmbient,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.augmentation_injection,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.augmentation_projection,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.finiteSequence_connecting,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.connecting_square,
      ``ArithCoh.DRR.InsertionMaps.ExactTwoTerm,
      ``ArithCoh.DRR.InsertionMaps.ExactTwoTerm.extensionMap,
      ``ArithCoh.DRR.InsertionMaps.ExactTwoTerm.splitDifferential,
      ``ArithCoh.DRR.InsertionMaps.ExactTwoTerm.splitDifferential_apply,
      ``ArithCoh.DRR.InsertionMaps.ExactTwoTerm.splitToMiddle,
      ``ArithCoh.DRR.InsertionMaps.ExactTwoTerm.splitToMiddle_isQuasiIso,
      ``ArithCoh.DRR.InsertionMaps.insertionScalar,
      ``ArithCoh.DRR.InsertionMaps.insertionScalar_ne_zero,
      ``ArithCoh.DRR.InsertionMaps.insertionScalar_lattices,
      ``ArithCoh.DRR.InsertionMaps.twoTermInsertionMap,
      ``ArithCoh.DRR.InsertionMaps.twoTermInsertionMap_coordinate,
      ``ArithCoh.DRR.InsertionMaps.twoTermInsertionMap_section_independent,
      ``ArithCoh.DRR.InsertionMaps.canonicalInsertionMap,
      ``ArithCoh.SerreLambda.modelDeterminantComparison_unique,
      ``ArithCoh.SerreLambda.modelDeterminantComparison_refl,
      ``ArithCoh.SerreLambda.modelDeterminantComparison_trans,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleLeftExterior,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleLeftExterior_tmul,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleMiddleExterior,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleInputExterior,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleInsertion_coordinate,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleProduct_frame,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleInsertion_exterior,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleDifferential_product,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleInsertion_cohomology,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.determinantScalar_complexBaseChange,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.productBasis_complexBaseChange,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalComplexProduct,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalComplexProduct_tmul,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalComplexProduct_frame,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.productSection,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.productSplit,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.genericProductSplit,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.emptySection,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.emptyRowScalar_one,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.coneCoordinate_square,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.cone_scalar_rows,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleQuotientExterior,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleQuotientExterior_tmul,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleQuotientPointExterior,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleQuotientPointExterior_tmul,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.coneSection,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.coneOutputShear,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.cone_factor,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.mixedRankEquality,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.cone_mixed_scalar,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.cycleLift,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.cycleLift_quotient,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.ambientExtension_exists,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.ambientExtension,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.ambientExtension_image,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.finiteExtension,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.finiteExtension_class,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.correction_exists,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.correction,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.correction_d,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.adjustedLift,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.adjustedLift_quotient,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.adjustedLift_d,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.differential,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.differential_apply,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.toMiddle,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.toMiddle_f0_apply,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.toMiddle_f1_apply,
      ``ArithCoh.DRR.InsertionMaps.ExtensionModel.toMiddle_quotient] do
    unless (← Lean.getEnv).contains name do
      throwError "Missing original declaration {name}"
    let err ← IO.getStderr
    err.putStrLn s!"INSERTION SCALAR TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"INSERTION SCALAR TYPE RETURNED {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n =>
      n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom for {name}: {axioms}"
    err.putStrLn s!"INSERTION SCALAR AXIOMS RETURNED {name}"
    err.flush
