-- Generated from the 133 imported SerreLambda modules. No module header: this is an audit.
-- drr-branch merge (2026-10-30): six imported facades now re-export Core modules and hold no
-- declarations, so the Core modules that received their declarations are selected instead.
-- Run only after the owner has cold-built the exact recursive source closure.
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import RequestProject.SerreLambda.AffineResolutionHomRowMap
import RequestProject.SerreLambda.AffineResolutionHomRowNaturality
import RequestProject.SerreLambda.ArithmeticSerreCanonical
import RequestProject.SerreLambda.ArithmeticSerreChosenTraceFactorization
import RequestProject.SerreLambda.ArithmeticSerreCoverDeterminant
import RequestProject.SerreLambda.ArithmeticSerreCoverGeometry
import RequestProject.SerreLambda.ArithmeticSerreDeterminant
import RequestProject.SerreLambda.ArithmeticSerreDualModelDeterminant
import RequestProject.SerreLambda.ArithmeticSerreExtTargetNaturality
import RequestProject.SerreLambda.ArithmeticSerreGeometricInverseNaturality
import RequestProject.SerreLambda.ArithmeticSerreGeometricModelDeterminant
import RequestProject.SerreLambda.ArithmeticSerreGeometricRoof
import RequestProject.SerreLambda.ArithmeticSerreGeometricTraceNaturality
import RequestProject.SerreLambda.ArithmeticSerreLineNaturality
import RequestProject.SerreLambda.ArithmeticSerreModelDeterminant
import RequestProject.SerreLambda.ArithmeticSerreModelGeometry
import RequestProject.SerreLambda.ArithmeticSerreModelLiftComparison
import RequestProject.SerreLambda.ArithmeticSerreModelRecovery
import RequestProject.SerreLambda.ArithmeticSerreModelTraceComparison
import RequestProject.SerreLambda.ArithmeticSerreSourceModelMaps
import RequestProject.SerreLambda.ArithmeticSerreTargetCoordinates
import RequestProject.SerreLambda.ArithmeticSerreTargetNaturality
import RequestProject.SerreLambda.CechAlternatingOrderedComparison
import RequestProject.SerreLambda.CechRefinementHomotopy
import RequestProject.SerreLambda.CommonCechModelHomotopy
import RequestProject.SerreLambda.CommonCechSourceMap
import RequestProject.SerreLambda.CommonCechSourceModelHomotopy
import RequestProject.SerreLambda.CommonTwistAffineComparison
import RequestProject.SerreLambda.CommonTwistAffineResolution
import RequestProject.SerreLambda.CommonTwistCechComparison
import RequestProject.SerreLambda.CommonTwistDualAffineComparison
import RequestProject.SerreLambda.CommonTwistDualAffineTarget
import RequestProject.SerreLambda.CommonTwistDualSheafComparison
import RequestProject.SerreLambda.CommonTwistDualSheafComplex
import RequestProject.SerreLambda.CommonTwistDualSheafQuasiIso
import RequestProject.SerreLambda.CommonTwistDualSheafTranspose
import RequestProject.SerreLambda.CommonTwistDualTargetNaturality
import RequestProject.SerreLambda.CommonTwistDualTotalColumns
import RequestProject.SerreLambda.CommonTwistDualTotalComparison
import RequestProject.SerreLambda.CommonTwistDualTotalMaps
import RequestProject.SerreLambda.CommonTwistDualTotalNaturality
import RequestProject.SerreLambda.CommonTwistFiniteModelComparison
import RequestProject.SerreLambda.CommonTwistFiniteTraceNaturality
import RequestProject.SerreLambda.CommonTwistPolyComparison
import RequestProject.SerreLambda.CommonTwistPolyData
import RequestProject.SerreLambda.CommonTwistPullback
import RequestProject.SerreLambda.CommonTwistResolution
import RequestProject.SerreLambda.CommonTwistSerreLiftNaturality
import RequestProject.SerreLambda.CommonTwistSerreProjection
import RequestProject.SerreLambda.CommonTwistSerreRoof
import RequestProject.SerreLambda.CommonTwistSerreRoofNaturality
import RequestProject.SerreLambda.CommonTwistSerreTruncation
import RequestProject.SerreLambda.CommonTwistSheafAugmentation
import RequestProject.SerreLambda.CommonTwistTotalAugmentation
import RequestProject.SerreLambda.CommonTwistTotalColumns
import RequestProject.SerreLambda.CommonTwistTotalCoordinates
import RequestProject.SerreLambda.CommonTwistTotalDifferential
import RequestProject.SerreLambda.CommonTwistTotalEvaluation
import RequestProject.SerreLambda.CommonTwistTotalIso
import RequestProject.SerreLambda.CommonTwistTotalKProjective
import RequestProject.SerreLambda.CommonTwistTotalQuasiIso
import RequestProject.SerreLambda.CommonTwistTotalSheafResolution
import RequestProject.SerreLambda.CommonTwistTraceComparison
import RequestProject.SerreLambda.CurveCechAnchorComparison
import RequestProject.SerreLambda.CurveCechAnchorSections
import RequestProject.SerreLambda.CurveCoverGeometricModels
import RequestProject.SerreLambda.CurveCoverModelComparison
import RequestProject.SerreLambda.CurveCoverModelLift
import RequestProject.SerreLambda.FiniteModelShiftedDualNaturality
import RequestProject.SerreLambda.FiniteModelShiftedDualNaturalityAlong
import RequestProject.SerreLambda.FramedExtSourceNaturality
import RequestProject.SerreLambda.GeometricTraceHomotopyAssembly
import RequestProject.SerreLambda.GeometricTraceNaturalityAssembly
import RequestProject.SerreLambda.IntegralCoverDeterminant
import RequestProject.SerreLambda.IntegralDeterminantComposition
import RequestProject.SerreLambda.IntegralDeterminantLineMaps
import RequestProject.SerreLambda.IntegralActualDualCore
import RequestProject.SerreLambda.IntegralConeTransportCore
import RequestProject.SerreLambda.IntegralDeterminantCompositionCore
import RequestProject.SerreLambda.IntegralDeterminantCoordinatesCore
import RequestProject.SerreLambda.IntegralDualConeNaturalityCore
import RequestProject.SerreLambda.IntegralDualDeterminantCoherenceCore
import RequestProject.SerreLambda.IntegralDualDeterminantNaturalityCore
import RequestProject.SerreLambda.IntegralDualLatticeCoordinatesCore
import RequestProject.SerreLambda.IntegralReversalDualCore
import RequestProject.SerreLambda.IntegralSerreDeterminantNaturalityCore
import RequestProject.SerreLambda.TwoTermCochainHomotopyCore
import RequestProject.SerreLambda.TwoTermCochainMapsCore
import RequestProject.SerreLambda.TwoTermComparisonCore
import RequestProject.SerreLambda.IntegralDualDeterminant
import RequestProject.SerreLambda.IntegralDualDeterminantCoherence
import RequestProject.SerreLambda.IntegralDualDeterminantNaturality
import RequestProject.SerreLambda.IntegralDualLatticeCoordinates
import RequestProject.SerreLambda.IntegralDualNaturality
import RequestProject.SerreLambda.IntegralModelDeterminant
import RequestProject.SerreLambda.IntegralModelMapFamily
import RequestProject.SerreLambda.IntegralSerreDeterminantHomotopy
import RequestProject.SerreLambda.IntegralSerreDeterminantNaturality
import RequestProject.SerreLambda.IntegralTwoTermDeterminantTransport
import RequestProject.SerreLambda.LineInverseCoherence
import RequestProject.SerreLambda.LineInverseEvaluationNaturality
import RequestProject.SerreLambda.LineInverseNaturality
import RequestProject.SerreLambda.LineInversePairing
import RequestProject.SerreLambda.LinearEquivSandwich
import RequestProject.SerreLambda.LinearEquivSandwichCoherence
import RequestProject.SerreLambda.PolyTotalMorphism
import RequestProject.SerreLambda.PolyTotalTraceNaturality
import RequestProject.SerreLambda.QuasicoherentCoverDeterminant
import RequestProject.SerreLambda.S3BSerreAffineExtNormalization
import RequestProject.SerreLambda.S3BSerreAffineHomology
import RequestProject.SerreLambda.S3BSerreCechComponents
import RequestProject.SerreLambda.S3BSerreCechDifferential
import RequestProject.SerreLambda.S3BSerreCechQuasiIso
import RequestProject.SerreLambda.S3BSerreCechSingle
import RequestProject.SerreLambda.S3BSerreCechTotal
import RequestProject.SerreLambda.S3BSerreCoefficientCech
import RequestProject.SerreLambda.S3BSerreDualTotalComparison
import RequestProject.SerreLambda.S3BSerreEvaluationHomology
import RequestProject.SerreLambda.S3BSerreFiniteFiltration
import RequestProject.SerreLambda.S3BSerreFiniteModel
import RequestProject.SerreLambda.S3BSerreGlobalHomologyProjection
import RequestProject.SerreLambda.S3BSerreLaurentColumns
import RequestProject.SerreLambda.S3BSerreSourceNaturality
import RequestProject.SerreLambda.S3BSerreSourceScalar
import RequestProject.SerreLambda.S3BSerreTruncation
import RequestProject.SerreLambda.S3BSerreTruncationAffine
import RequestProject.SerreLambda.S3BSerreTruncationCore
import RequestProject.SerreLambda.S3BSerreTruncationEvaluation
import RequestProject.SerreLambda.S3BSerreTruncationKernel
import RequestProject.SerreLambda.S3BSerreTwoTermComparison
import RequestProject.SerreLambda.S3BSerreTwoTermHomotopy
import RequestProject.SerreLambda.S3BSerreTwoTermInverse
import RequestProject.SerreLambda.SerreCechSingleNaturality
import RequestProject.SerreLambda.SerreDualEvaluationExtension
import RequestProject.SerreLambda.SerreEvaluationCycleProjection
import RequestProject.SerreLambda.SerreEvaluationHomologyComparison
import RequestProject.SerreLambda.SerreNatTruncationNaturality
import RequestProject.SerreLambda.SerreSheafQuasiIsoOnBasis
import RequestProject.SerreLambda.SerreSourcePairAffineBasis
import RequestProject.SerreLambda.SheafTensorFrameCoordinates
import RequestProject.SerreLambda.SheafTensorSectionExt
import RequestProject.SerreLambda.TwistSumMatrixComposition
import RequestProject.SerreLambda.TwoTermCochainExtraction
import RequestProject.SerreLambda.TwoTermGeometricHomotopy
import RequestProject.SerreLambda.TwoTermInverseTransportHomotopy
import RequestProject.SerreLambda.TwoTermSerreInverseNaturality

open Lean Elab Command

set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "S6_AUDIT_REQUIRES_PRIVATE_IMPORT_MODE"
  logInfo "S6_AUDIT_PRIVATE_IMPORT_MODE_PASSED"
  let selectedModules : Array Name := #[
    `RequestProject.SerreLambda.AffineResolutionHomRowMap,
    `RequestProject.SerreLambda.AffineResolutionHomRowNaturality,
    `RequestProject.SerreLambda.ArithmeticSerreCanonical,
    `RequestProject.SerreLambda.ArithmeticSerreChosenTraceFactorization,
    `RequestProject.SerreLambda.ArithmeticSerreCoverDeterminant,
    `RequestProject.SerreLambda.ArithmeticSerreCoverGeometry,
    `RequestProject.SerreLambda.ArithmeticSerreDeterminant,
    `RequestProject.SerreLambda.ArithmeticSerreDualModelDeterminant,
    `RequestProject.SerreLambda.ArithmeticSerreExtTargetNaturality,
    `RequestProject.SerreLambda.ArithmeticSerreGeometricInverseNaturality,
    `RequestProject.SerreLambda.ArithmeticSerreGeometricModelDeterminant,
    `RequestProject.SerreLambda.ArithmeticSerreGeometricRoof,
    `RequestProject.SerreLambda.ArithmeticSerreGeometricTraceNaturality,
    `RequestProject.SerreLambda.ArithmeticSerreLineNaturality,
    `RequestProject.SerreLambda.ArithmeticSerreModelDeterminant,
    `RequestProject.SerreLambda.ArithmeticSerreModelGeometry,
    `RequestProject.SerreLambda.ArithmeticSerreModelLiftComparison,
    `RequestProject.SerreLambda.ArithmeticSerreModelRecovery,
    `RequestProject.SerreLambda.ArithmeticSerreModelTraceComparison,
    `RequestProject.SerreLambda.ArithmeticSerreSourceModelMaps,
    `RequestProject.SerreLambda.ArithmeticSerreTargetCoordinates,
    `RequestProject.SerreLambda.ArithmeticSerreTargetNaturality,
    `RequestProject.SerreLambda.CechAlternatingOrderedComparison,
    `RequestProject.SerreLambda.CechRefinementHomotopy,
    `RequestProject.SerreLambda.CommonCechModelHomotopy,
    `RequestProject.SerreLambda.CommonCechSourceMap,
    `RequestProject.SerreLambda.CommonCechSourceModelHomotopy,
    `RequestProject.SerreLambda.CommonTwistAffineComparison,
    `RequestProject.SerreLambda.CommonTwistAffineResolution,
    `RequestProject.SerreLambda.CommonTwistCechComparison,
    `RequestProject.SerreLambda.CommonTwistDualAffineComparison,
    `RequestProject.SerreLambda.CommonTwistDualAffineTarget,
    `RequestProject.SerreLambda.CommonTwistDualSheafComparison,
    `RequestProject.SerreLambda.CommonTwistDualSheafComplex,
    `RequestProject.SerreLambda.CommonTwistDualSheafQuasiIso,
    `RequestProject.SerreLambda.CommonTwistDualSheafTranspose,
    `RequestProject.SerreLambda.CommonTwistDualTargetNaturality,
    `RequestProject.SerreLambda.CommonTwistDualTotalColumns,
    `RequestProject.SerreLambda.CommonTwistDualTotalComparison,
    `RequestProject.SerreLambda.CommonTwistDualTotalMaps,
    `RequestProject.SerreLambda.CommonTwistDualTotalNaturality,
    `RequestProject.SerreLambda.CommonTwistFiniteModelComparison,
    `RequestProject.SerreLambda.CommonTwistFiniteTraceNaturality,
    `RequestProject.SerreLambda.CommonTwistPolyComparison,
    `RequestProject.SerreLambda.CommonTwistPolyData,
    `RequestProject.SerreLambda.CommonTwistPullback,
    `RequestProject.SerreLambda.CommonTwistResolution,
    `RequestProject.SerreLambda.CommonTwistSerreLiftNaturality,
    `RequestProject.SerreLambda.CommonTwistSerreProjection,
    `RequestProject.SerreLambda.CommonTwistSerreRoof,
    `RequestProject.SerreLambda.CommonTwistSerreRoofNaturality,
    `RequestProject.SerreLambda.CommonTwistSerreTruncation,
    `RequestProject.SerreLambda.CommonTwistSheafAugmentation,
    `RequestProject.SerreLambda.CommonTwistTotalAugmentation,
    `RequestProject.SerreLambda.CommonTwistTotalColumns,
    `RequestProject.SerreLambda.CommonTwistTotalCoordinates,
    `RequestProject.SerreLambda.CommonTwistTotalDifferential,
    `RequestProject.SerreLambda.CommonTwistTotalEvaluation,
    `RequestProject.SerreLambda.CommonTwistTotalIso,
    `RequestProject.SerreLambda.CommonTwistTotalKProjective,
    `RequestProject.SerreLambda.CommonTwistTotalQuasiIso,
    `RequestProject.SerreLambda.CommonTwistTotalSheafResolution,
    `RequestProject.SerreLambda.CommonTwistTraceComparison,
    `RequestProject.SerreLambda.CurveCechAnchorComparison,
    `RequestProject.SerreLambda.CurveCechAnchorSections,
    `RequestProject.SerreLambda.CurveCoverGeometricModels,
    `RequestProject.SerreLambda.CurveCoverModelComparison,
    `RequestProject.SerreLambda.CurveCoverModelLift,
    `RequestProject.SerreLambda.FiniteModelShiftedDualNaturality,
    `RequestProject.SerreLambda.FiniteModelShiftedDualNaturalityAlong,
    `RequestProject.SerreLambda.FramedExtSourceNaturality,
    `RequestProject.SerreLambda.GeometricTraceHomotopyAssembly,
    `RequestProject.SerreLambda.GeometricTraceNaturalityAssembly,
    `RequestProject.SerreLambda.IntegralCoverDeterminant,
    `RequestProject.SerreLambda.IntegralDeterminantLineMaps,
    `RequestProject.SerreLambda.IntegralActualDualCore,
    `RequestProject.SerreLambda.IntegralConeTransportCore,
    `RequestProject.SerreLambda.IntegralDeterminantCompositionCore,
    `RequestProject.SerreLambda.IntegralDeterminantCoordinatesCore,
    `RequestProject.SerreLambda.IntegralDualConeNaturalityCore,
    `RequestProject.SerreLambda.IntegralDualDeterminantCoherenceCore,
    `RequestProject.SerreLambda.IntegralDualDeterminantNaturalityCore,
    `RequestProject.SerreLambda.IntegralDualLatticeCoordinatesCore,
    `RequestProject.SerreLambda.IntegralReversalDualCore,
    `RequestProject.SerreLambda.IntegralSerreDeterminantNaturalityCore,
    `RequestProject.SerreLambda.TwoTermCochainHomotopyCore,
    `RequestProject.SerreLambda.TwoTermCochainMapsCore,
    `RequestProject.SerreLambda.TwoTermComparisonCore,
    `RequestProject.SerreLambda.IntegralDualDeterminant,
    `RequestProject.SerreLambda.IntegralModelDeterminant,
    `RequestProject.SerreLambda.IntegralModelMapFamily,
    `RequestProject.SerreLambda.IntegralSerreDeterminantHomotopy,
    `RequestProject.SerreLambda.IntegralTwoTermDeterminantTransport,
    `RequestProject.SerreLambda.LineInverseCoherence,
    `RequestProject.SerreLambda.LineInverseEvaluationNaturality,
    `RequestProject.SerreLambda.LineInverseNaturality,
    `RequestProject.SerreLambda.LineInversePairing,
    `RequestProject.SerreLambda.LinearEquivSandwich,
    `RequestProject.SerreLambda.LinearEquivSandwichCoherence,
    `RequestProject.SerreLambda.PolyTotalMorphism,
    `RequestProject.SerreLambda.PolyTotalTraceNaturality,
    `RequestProject.SerreLambda.QuasicoherentCoverDeterminant,
    `RequestProject.SerreLambda.S3BSerreAffineExtNormalization,
    `RequestProject.SerreLambda.S3BSerreAffineHomology,
    `RequestProject.SerreLambda.S3BSerreCechComponents,
    `RequestProject.SerreLambda.S3BSerreCechDifferential,
    `RequestProject.SerreLambda.S3BSerreCechQuasiIso,
    `RequestProject.SerreLambda.S3BSerreCechSingle,
    `RequestProject.SerreLambda.S3BSerreCechTotal,
    `RequestProject.SerreLambda.S3BSerreCoefficientCech,
    `RequestProject.SerreLambda.S3BSerreDualTotalComparison,
    `RequestProject.SerreLambda.S3BSerreEvaluationHomology,
    `RequestProject.SerreLambda.S3BSerreFiniteFiltration,
    `RequestProject.SerreLambda.S3BSerreFiniteModel,
    `RequestProject.SerreLambda.S3BSerreGlobalHomologyProjection,
    `RequestProject.SerreLambda.S3BSerreLaurentColumns,
    `RequestProject.SerreLambda.S3BSerreSourceNaturality,
    `RequestProject.SerreLambda.S3BSerreSourceScalar,
    `RequestProject.SerreLambda.S3BSerreTruncation,
    `RequestProject.SerreLambda.S3BSerreTruncationAffine,
    `RequestProject.SerreLambda.S3BSerreTruncationCore,
    `RequestProject.SerreLambda.S3BSerreTruncationEvaluation,
    `RequestProject.SerreLambda.S3BSerreTruncationKernel,
    `RequestProject.SerreLambda.S3BSerreTwoTermComparison,
    `RequestProject.SerreLambda.S3BSerreTwoTermHomotopy,
    `RequestProject.SerreLambda.S3BSerreTwoTermInverse,
    `RequestProject.SerreLambda.SerreCechSingleNaturality,
    `RequestProject.SerreLambda.SerreDualEvaluationExtension,
    `RequestProject.SerreLambda.SerreEvaluationCycleProjection,
    `RequestProject.SerreLambda.SerreEvaluationHomologyComparison,
    `RequestProject.SerreLambda.SerreNatTruncationNaturality,
    `RequestProject.SerreLambda.SerreSheafQuasiIsoOnBasis,
    `RequestProject.SerreLambda.SerreSourcePairAffineBasis,
    `RequestProject.SerreLambda.SheafTensorFrameCoordinates,
    `RequestProject.SerreLambda.SheafTensorSectionExt,
    `RequestProject.SerreLambda.TwistSumMatrixComposition,
    `RequestProject.SerreLambda.TwoTermCochainExtraction,
    `RequestProject.SerreLambda.TwoTermGeometricHomotopy,
    `RequestProject.SerreLambda.TwoTermInverseTransportHomotopy,
    `RequestProject.SerreLambda.TwoTermSerreInverseNaturality
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut selectedModuleIndices : Std.HashMap Name Nat := {}
  for i in [:selectedModules.size] do
    selectedModuleIndices := selectedModuleIndices.insert selectedModules[i]! i
  let mut selected : Array (Name × Name) := #[]
  let mut counts : Array Nat := Array.replicate selectedModules.size 0
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.allImportedModuleNames[idx.toNat]!
      if let some selectedIdx := selectedModuleIndices[modName]? then
        unless (env.checked.get.find? name).isSome do
          throwError m!"S6_AUDIT_MISSING_KERNEL_DECLARATION {name}"
        selected := selected.push (modName, name)
        counts := counts.set! selectedIdx (counts[selectedIdx]! + 1)
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"S6_AUDIT_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"S6_AUDIT_MODULE {selectedModules[i]!} {counts[i]!}"
  -- Traverse all declaration closures with a shared visited set, including generated constants.
  -- A single aggregate closure proves that every selected declaration uses only allowed axioms.
  let traverse : Lean.CollectAxioms.M Unit := do
    for (_, name) in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for (_, name) in selected do
    unless state.visited.contains name do
      throwError m!"S6_AUDIT_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"S6_AUDIT_UNEXPECTED_AXIOMS {unexpected.toList}"
  for (modName, name) in selected do
    logInfo m!"S6_AUDIT_DECLARATION {modName} {name}"
  logInfo m!"S6_AUDIT_AGGREGATE_AXIOMS {state.axioms.toList}"
  logInfo m!"S6_AUDIT_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"S6_AUDIT_TOTAL_DECLARATIONS {selected.size}"
  logInfo "S6_AUDIT_PASSED"

#print axioms ArithCoh.SerreLambda.SERRE_lambda
#print axioms ArithCoh.SerreLambda.SERRE_lambda_eq_recomputed_geometric
#print axioms ArithCoh.SerreLambda.SERRE_lambda_models_geometric
#print axioms ArithCoh.SerreLambda.SERRE_lambda_models_source
#print axioms ArithCoh.SerreLambda.SERRE_lambda_models_target
#print axioms ArithCoh.SerreLambda.SERRE_lambda_covers_geometric
#print axioms ArithCoh.SerreLambda.SERRE_lambda_covers_source
#print axioms ArithCoh.SerreLambda.SERRE_lambda_covers_target
#print axioms ArithCoh.SerreLambda.SERRE_lambda_naturality
#print axioms ArithCoh.SerreLambda.SERRE_lambda_inverse_evaluation
#print axioms ArithCoh.SerreLambda.SERRE_lambda_eq_model_family
#print axioms ArithCoh.SerreLambda.SERRE_lambda_eq_cover_family
#print axioms ArithCoh.SerreLambda.SERRE_lambda_models_naturality
#print axioms ArithCoh.SerreLambda.arithmeticSerreGeometricModelTrace_naturality
#print axioms ArithCoh.SerreLambda.arithmeticSerreGeometricModelInverse_naturality
