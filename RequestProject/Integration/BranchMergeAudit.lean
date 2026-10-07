import RequestProject.Parshin.PrymProducerBridge
import RequestProject.Parshin.PrymGramMetricAdapter
import RequestProject.SerreLambda.ArithmeticSerreCanonical
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import RequestProject.Archimedean.AffineChartCoordinate
import RequestProject.Archimedean.AffineChartTransitions
import RequestProject.Archimedean.AffineChartTransitionsAudit
import RequestProject.Archimedean.AffineComplexPoint
import RequestProject.Archimedean.AffineGeneratorPoint
import RequestProject.Archimedean.AffinePointRestriction
import RequestProject.Archimedean.AffinePointRestrictionAudit
import RequestProject.Archimedean.AffinePointTensorTopology
import RequestProject.Archimedean.AffineSchemeChartRestriction
import RequestProject.Archimedean.AffineSchemePoint
import RequestProject.Archimedean.AffineSchemePointAudit
import RequestProject.Archimedean.AffineSchemePresentationChart
import RequestProject.Archimedean.AffineSchemePresentationTransitions
import RequestProject.Archimedean.AffineSectionPresentation
import RequestProject.Archimedean.AlgebraicFibres
import RequestProject.Archimedean.AlgebraicFibresAudit
import RequestProject.Archimedean.AntiComplexTwoFormVanishing
import RequestProject.Archimedean.AntiComplexTwoFormVanishingAxiomAudit
import RequestProject.Archimedean.ChartExteriorDerivative
import RequestProject.Archimedean.ChartForms
import RequestProject.Archimedean.ChartLocalAudit
import RequestProject.Archimedean.ChartRegularCurrent
import RequestProject.Archimedean.ChartStokes
import RequestProject.Archimedean.ChartWirtinger
import RequestProject.Archimedean.ChartWirtingerCovariance
import RequestProject.Archimedean.CommonPrincipalChartTransition
import RequestProject.Archimedean.CommonPrincipalChartTransitionAudit
import RequestProject.Archimedean.CommonPrincipalPoint
import RequestProject.Archimedean.CommonPrincipalPointAudit
import RequestProject.Archimedean.ComplexFibre01Coefficients
import RequestProject.Archimedean.ComplexFibre01CoefficientsAxiomAudit
import RequestProject.Archimedean.ComplexFibreAffinePointAudit
import RequestProject.Archimedean.ComplexFibreAffinePoints
import RequestProject.Archimedean.ComplexFibreBoundedCoordinates
import RequestProject.Archimedean.ComplexFibreChartCompatibility
import RequestProject.Archimedean.ComplexFibreChartCompatibilityAudit
import RequestProject.Archimedean.ComplexFibreChartSections
import RequestProject.Archimedean.ComplexFibreChartSectionsAudit
import RequestProject.Archimedean.ComplexFibreChartTensor
import RequestProject.Archimedean.ComplexFibreChartedSpace
import RequestProject.Archimedean.ComplexFibreChartedSpaceAudit
import RequestProject.Archimedean.ComplexFibreChosenChart
import RequestProject.Archimedean.ComplexFibreCompact
import RequestProject.Archimedean.ComplexFibreCoordinateOverlaps
import RequestProject.Archimedean.ComplexFibreCountability
import RequestProject.Archimedean.ComplexFibreGlobalAnalyticAudit
import RequestProject.Archimedean.ComplexFibreGlobalScalarDolbeault
import RequestProject.Archimedean.ComplexFibreGlobalScalarDolbeaultAxiomAudit
import RequestProject.Archimedean.ComplexFibreGlobalTransitions
import RequestProject.Archimedean.ComplexFibreGradedScalarDolbeault
import RequestProject.Archimedean.ComplexFibreGradedScalarDolbeaultAxiomAudit
import RequestProject.Archimedean.ComplexFibreHausdorff
import RequestProject.Archimedean.ComplexFibreIsManifold
import RequestProject.Archimedean.ComplexFibreLocalChart
import RequestProject.Archimedean.ComplexFibreLocalChartAudit
import RequestProject.Archimedean.ComplexFibreLocalCompactness
import RequestProject.Archimedean.ComplexFibrePointTopology
import RequestProject.Archimedean.ComplexFibreRegularChart
import RequestProject.Archimedean.ComplexFibreScalarDolbeault
import RequestProject.Archimedean.ComplexFibreScalarDolbeaultAudit
import RequestProject.Archimedean.ComplexFibreSmoothPresentation
import RequestProject.Archimedean.ComplexFibreSmoothScalarDolbeault
import RequestProject.Archimedean.ComplexFibreSmoothScalarDolbeaultAxiomAudit
import RequestProject.Archimedean.ComplexFibreTopologyAudit
import RequestProject.Archimedean.ComplexFibreWirtingerCovariance
import RequestProject.Archimedean.GlobalPointAffineTopology
import RequestProject.Archimedean.GlobalPointAffineTopologyAudit
import RequestProject.Archimedean.GlobalPointHausdorff
import RequestProject.Archimedean.GlobalPointTopologyAudit
import RequestProject.Archimedean.GlobalSchemePoint
import RequestProject.Archimedean.GlobalSchemePointAudit
import RequestProject.Archimedean.ImplicitZeroSliceAudit
import RequestProject.Archimedean.ImplicitZeroSliceChart
import RequestProject.Archimedean.OriginalCurveSectionGeneration
import RequestProject.Archimedean.OriginalCurveSectionGenerationAudit
import RequestProject.Archimedean.PolynomialAnalyticAudit
import RequestProject.Archimedean.PolynomialComplementImplicit
import RequestProject.Archimedean.PolynomialDerivative
import RequestProject.Archimedean.PolynomialImplicit
import RequestProject.Archimedean.PolynomialJacobian
import RequestProject.Archimedean.PolynomialLocalChartAudit
import RequestProject.Archimedean.PolynomialZeroLocusChart
import RequestProject.Archimedean.PresentationComplement
import RequestProject.Archimedean.PresentationPointAudit
import RequestProject.Archimedean.PresentationPointHomeomorph
import RequestProject.Archimedean.PrincipalAffinePointEquiv
import RequestProject.Archimedean.PrincipalAffinePointEquivAudit
import RequestProject.Archimedean.PrincipalAffinePoints
import RequestProject.Archimedean.PrincipalAffinePointsAudit
import RequestProject.Archimedean.PrincipalChartAnalytic
import RequestProject.Archimedean.ProjectiveCoordinateGeneration
import RequestProject.Archimedean.ProjectiveCoordinateGenerationAudit
import RequestProject.Archimedean.ProjectiveSectionGeneration
import RequestProject.Archimedean.ProjectiveSectionGenerationAudit
import RequestProject.Archimedean.SmoothAffinePointPresentation
import RequestProject.Archimedean.SmoothAffinePresentation
import RequestProject.Archimedean.SmoothAffinePresentationAudit
import RequestProject.Archimedean.TestFunctionDerivative
import RequestProject.DRR.Divisor.AffineChartSections
import RequestProject.DRR.Divisor.ClosedUnitEpi
import RequestProject.DRR.Divisor.CurveCrossEffect
import RequestProject.DRR.Divisor.CurveSerreVanishing
import RequestProject.DRR.Divisor.DivisorAudit
import RequestProject.DRR.Divisor.Insertion
import RequestProject.DRR.Divisor.NormLine
import RequestProject.DRR.Divisor.NormLineProjective
import RequestProject.DRR.Divisor.NormLineTensor
import RequestProject.DRR.Divisor.NormMultiplicative
import RequestProject.DRR.Divisor.PositiveTwist
import RequestProject.DRR.Divisor.PullbackChart
import RequestProject.DRR.Divisor.SheafLambdaExact
import RequestProject.DRR.Divisor.TwistTensor
import RequestProject.DRR.LambdaExact
import RequestProject.DRR.LambdaExactAudit
import RequestProject.FiniteHermitian.AcyclicNaturality
import RequestProject.FiniteHermitian.AcyclicTransport
import RequestProject.FiniteHermitian.CohomologyDeterminant
import RequestProject.FiniteHermitian.DeterminantLine
import RequestProject.FiniteHermitian.DeterminantMap
import RequestProject.FiniteHermitian.DeterminantSum
import RequestProject.FiniteHermitian.FiniteAcyclicAudit
import RequestProject.FiniteHermitian.FiniteBlocksAudit
import RequestProject.FiniteHermitian.FiniteCoherenceAudit
import RequestProject.FiniteHermitian.FiniteCompletionAudit
import RequestProject.FiniteHermitian.FiniteHarmonicAudit
import RequestProject.FiniteHermitian.FiniteSpectralCutoff
import RequestProject.FiniteHermitian.HarmonicCohomology
import RequestProject.FiniteHermitian.HarmonicDecomposition
import RequestProject.FiniteHermitian.HarmonicDeterminant
import RequestProject.FiniteHermitian.HarmonicDeterminantAudit
import RequestProject.FiniteHermitian.OrthogonalBlocks
import RequestProject.FiniteHermitian.ScalarRegressions
import RequestProject.FiniteHermitian.SpectralBasisTransport
import RequestProject.Mumford.FiniteCoverTransport
import RequestProject.Mumford.GenericLine
import RequestProject.Mumford.GenericSectionAudit
import RequestProject.Mumford.GlobalMumford
import RequestProject.Mumford.MumZero
import RequestProject.Mumford.MumfordAudit
import RequestProject.Mumford.NodeCotangentDefect
import RequestProject.Mumford.NodeDefectAudit
import RequestProject.Mumford.RootDescent
import RequestProject.Mumford.SemistableBookkeeping
import RequestProject.ProjectiveFiniteness.EventualGlobalGeneration
import RequestProject.ProjectiveFiniteness.ModuleSections
import RequestProject.ProjectiveFiniteness.SerreVanishing
import RequestProject.ProjectiveFiniteness.SerreVanishingAudit
import RequestProject.ProjectiveFiniteness.TwistFunctor
import RequestProject.SerreLambda.ArithmeticSerreCanonicalAudit
import RequestProject.SerreLambda.ArithmeticSerreClass
import RequestProject.SerreLambda.ArithmeticSerreModelCoverCheckpointAudit
import RequestProject.SerreLambda.FiniteModelCodifferentTensor
import RequestProject.SerreLambda.IntegralDeterminantTransportAudit
import RequestProject.SerreLambda.IntegralDualDeterminantRegressions
import RequestProject.SerreLambda.P1AugmentationGlobalNormalization
import RequestProject.SerreLambda.P1AugmentationRoofColumnZero
import RequestProject.SerreLambda.P1AugmentationRoofComparison
import RequestProject.SerreLambda.P1AugmentationRoofCoordinates
import RequestProject.SerreLambda.P1AugmentationRoofReadback
import RequestProject.SerreLambda.P1AugmentationTotalCoordinates
import RequestProject.SerreLambda.P1AugmentationTotalIdentification
import RequestProject.SerreLambda.P1AugmentationTranspose
import RequestProject.SerreLambda.P1CanonicalAugmentationNormalization
import RequestProject.SerreLambda.P1CanonicalHarmonicTrace
import RequestProject.SerreLambda.P1CanonicalSerreLambdaNormalization
import RequestProject.SerreLambda.P1CanonicalSerreLambdaNormalizationAudit
import RequestProject.SerreLambda.P1CechSingleCoordinates
import RequestProject.SerreLambda.P1CechSingleMapCoordinates
import RequestProject.SerreLambda.P1DeterminantRetraction
import RequestProject.SerreLambda.P1FiniteTraceExtraction
import RequestProject.SerreLambda.P1GeometricRoofSection
import RequestProject.SerreLambda.P1GeometricRoofSectionCore
import RequestProject.SerreLambda.P1HarmonicCoordinateQuasiIso
import RequestProject.SerreLambda.P1HarmonicDeterminantReduction
import RequestProject.SerreLambda.P1HarmonicModelCoordinates
import RequestProject.SerreLambda.P1HarmonicTraceNormalization
import RequestProject.SerreLambda.P1OneColumnTrace
import RequestProject.SerreLambda.P1S3BAugmentationTrace
import RequestProject.SerreLambda.P1SerreAugmentationCycle
import RequestProject.SerreLambda.P1SerreCycleNormalization
import RequestProject.SerreLambda.P1SerreDegreeZeroNormalization
import RequestProject.SerreLambda.P1SerreGeometricSetup
import RequestProject.SerreLambda.P1SerreLambdaNormalization
import RequestProject.SerreLambda.P1SerreTargetComparison
import RequestProject.SerreLambda.P1TargetFrameNormalization
import RequestProject.SerreLambda.S3BSerreCodifferentAudit
import RequestProject.SerreLambda.S3BSerreCodifferentComparison
import RequestProject.SerreLambda.S3BSerreFiniteModelAudit
import RequestProject.SerreLambda.S3BSerreGeneratorNormalization
import RequestProject.SerreLambda.S3BSerreGeometricCodifferent

open Lean Elab Command

set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "MERGE_AUDIT_REQUIRES_PRIVATE_IMPORT_MODE"
  logInfo "MERGE_AUDIT_PRIVATE_IMPORT_MODE_PASSED"
  let selectedModules : Array Name := #[
    `RequestProject.Archimedean.AffineChartCoordinate,
    `RequestProject.Archimedean.AffineChartTransitions,
    `RequestProject.Archimedean.AffineChartTransitionsAudit,
    `RequestProject.Archimedean.AffineComplexPoint,
    `RequestProject.Archimedean.AffineGeneratorPoint,
    `RequestProject.Archimedean.AffinePointRestriction,
    `RequestProject.Archimedean.AffinePointRestrictionAudit,
    `RequestProject.Archimedean.AffinePointTensorTopology,
    `RequestProject.Archimedean.AffineSchemeChartRestriction,
    `RequestProject.Archimedean.AffineSchemePoint,
    `RequestProject.Archimedean.AffineSchemePointAudit,
    `RequestProject.Archimedean.AffineSchemePresentationChart,
    `RequestProject.Archimedean.AffineSchemePresentationTransitions,
    `RequestProject.Archimedean.AffineSectionPresentation,
    `RequestProject.Archimedean.AlgebraicFibres,
    `RequestProject.Archimedean.AlgebraicFibresAudit,
    `RequestProject.Archimedean.AntiComplexTwoFormVanishing,
    `RequestProject.Archimedean.AntiComplexTwoFormVanishingAxiomAudit,
    `RequestProject.Archimedean.ChartExteriorDerivative,
    `RequestProject.Archimedean.ChartForms,
    `RequestProject.Archimedean.ChartLocalAudit,
    `RequestProject.Archimedean.ChartRegularCurrent,
    `RequestProject.Archimedean.ChartStokes,
    `RequestProject.Archimedean.ChartWirtinger,
    `RequestProject.Archimedean.ChartWirtingerCovariance,
    `RequestProject.Archimedean.CommonPrincipalChartTransition,
    `RequestProject.Archimedean.CommonPrincipalChartTransitionAudit,
    `RequestProject.Archimedean.CommonPrincipalPoint,
    `RequestProject.Archimedean.CommonPrincipalPointAudit,
    `RequestProject.Archimedean.ComplexFibre01Coefficients,
    `RequestProject.Archimedean.ComplexFibre01CoefficientsAxiomAudit,
    `RequestProject.Archimedean.ComplexFibreAffinePointAudit,
    `RequestProject.Archimedean.ComplexFibreAffinePoints,
    `RequestProject.Archimedean.ComplexFibreBoundedCoordinates,
    `RequestProject.Archimedean.ComplexFibreChartCompatibility,
    `RequestProject.Archimedean.ComplexFibreChartCompatibilityAudit,
    `RequestProject.Archimedean.ComplexFibreChartSections,
    `RequestProject.Archimedean.ComplexFibreChartSectionsAudit,
    `RequestProject.Archimedean.ComplexFibreChartTensor,
    `RequestProject.Archimedean.ComplexFibreChartedSpace,
    `RequestProject.Archimedean.ComplexFibreChartedSpaceAudit,
    `RequestProject.Archimedean.ComplexFibreChosenChart,
    `RequestProject.Archimedean.ComplexFibreCompact,
    `RequestProject.Archimedean.ComplexFibreCoordinateOverlaps,
    `RequestProject.Archimedean.ComplexFibreCountability,
    `RequestProject.Archimedean.ComplexFibreGlobalAnalyticAudit,
    `RequestProject.Archimedean.ComplexFibreGlobalScalarDolbeault,
    `RequestProject.Archimedean.ComplexFibreGlobalScalarDolbeaultAxiomAudit,
    `RequestProject.Archimedean.ComplexFibreGlobalTransitions,
    `RequestProject.Archimedean.ComplexFibreGradedScalarDolbeault,
    `RequestProject.Archimedean.ComplexFibreGradedScalarDolbeaultAxiomAudit,
    `RequestProject.Archimedean.ComplexFibreHausdorff,
    `RequestProject.Archimedean.ComplexFibreIsManifold,
    `RequestProject.Archimedean.ComplexFibreLocalChart,
    `RequestProject.Archimedean.ComplexFibreLocalChartAudit,
    `RequestProject.Archimedean.ComplexFibreLocalCompactness,
    `RequestProject.Archimedean.ComplexFibrePointTopology,
    `RequestProject.Archimedean.ComplexFibreRegularChart,
    `RequestProject.Archimedean.ComplexFibreScalarDolbeault,
    `RequestProject.Archimedean.ComplexFibreScalarDolbeaultAudit,
    `RequestProject.Archimedean.ComplexFibreSmoothPresentation,
    `RequestProject.Archimedean.ComplexFibreSmoothScalarDolbeault,
    `RequestProject.Archimedean.ComplexFibreSmoothScalarDolbeaultAxiomAudit,
    `RequestProject.Archimedean.ComplexFibreTopologyAudit,
    `RequestProject.Archimedean.ComplexFibreWirtingerCovariance,
    `RequestProject.Archimedean.GlobalPointAffineTopology,
    `RequestProject.Archimedean.GlobalPointAffineTopologyAudit,
    `RequestProject.Archimedean.GlobalPointHausdorff,
    `RequestProject.Archimedean.GlobalPointTopologyAudit,
    `RequestProject.Archimedean.GlobalSchemePoint,
    `RequestProject.Archimedean.GlobalSchemePointAudit,
    `RequestProject.Archimedean.ImplicitZeroSliceAudit,
    `RequestProject.Archimedean.ImplicitZeroSliceChart,
    `RequestProject.Archimedean.OriginalCurveSectionGeneration,
    `RequestProject.Archimedean.OriginalCurveSectionGenerationAudit,
    `RequestProject.Archimedean.PolynomialAnalyticAudit,
    `RequestProject.Archimedean.PolynomialComplementImplicit,
    `RequestProject.Archimedean.PolynomialDerivative,
    `RequestProject.Archimedean.PolynomialImplicit,
    `RequestProject.Archimedean.PolynomialJacobian,
    `RequestProject.Archimedean.PolynomialLocalChartAudit,
    `RequestProject.Archimedean.PolynomialZeroLocusChart,
    `RequestProject.Archimedean.PresentationComplement,
    `RequestProject.Archimedean.PresentationPointAudit,
    `RequestProject.Archimedean.PresentationPointHomeomorph,
    `RequestProject.Archimedean.PrincipalAffinePointEquiv,
    `RequestProject.Archimedean.PrincipalAffinePointEquivAudit,
    `RequestProject.Archimedean.PrincipalAffinePoints,
    `RequestProject.Archimedean.PrincipalAffinePointsAudit,
    `RequestProject.Archimedean.PrincipalChartAnalytic,
    `RequestProject.Archimedean.ProjectiveCoordinateGeneration,
    `RequestProject.Archimedean.ProjectiveCoordinateGenerationAudit,
    `RequestProject.Archimedean.ProjectiveSectionGeneration,
    `RequestProject.Archimedean.ProjectiveSectionGenerationAudit,
    `RequestProject.Archimedean.SmoothAffinePointPresentation,
    `RequestProject.Archimedean.SmoothAffinePresentation,
    `RequestProject.Archimedean.SmoothAffinePresentationAudit,
    `RequestProject.Archimedean.TestFunctionDerivative,
    `RequestProject.DRR.Divisor.AffineChartSections,
    `RequestProject.DRR.Divisor.ClosedUnitEpi,
    `RequestProject.DRR.Divisor.CurveCrossEffect,
    `RequestProject.DRR.Divisor.CurveSerreVanishing,
    `RequestProject.DRR.Divisor.DivisorAudit,
    `RequestProject.DRR.Divisor.Insertion,
    `RequestProject.DRR.Divisor.NormLine,
    `RequestProject.DRR.Divisor.NormLineProjective,
    `RequestProject.DRR.Divisor.NormLineTensor,
    `RequestProject.DRR.Divisor.NormMultiplicative,
    `RequestProject.DRR.Divisor.PositiveTwist,
    `RequestProject.DRR.Divisor.PullbackChart,
    `RequestProject.DRR.Divisor.SheafLambdaExact,
    `RequestProject.DRR.Divisor.TwistTensor,
    `RequestProject.DRR.LambdaExact,
    `RequestProject.DRR.LambdaExactAudit,
    `RequestProject.FiniteHermitian.AcyclicNaturality,
    `RequestProject.FiniteHermitian.AcyclicTransport,
    `RequestProject.FiniteHermitian.CohomologyDeterminant,
    `RequestProject.FiniteHermitian.DeterminantLine,
    `RequestProject.FiniteHermitian.DeterminantMap,
    `RequestProject.FiniteHermitian.DeterminantSum,
    `RequestProject.FiniteHermitian.FiniteAcyclicAudit,
    `RequestProject.FiniteHermitian.FiniteBlocksAudit,
    `RequestProject.FiniteHermitian.FiniteCoherenceAudit,
    `RequestProject.FiniteHermitian.FiniteCompletionAudit,
    `RequestProject.FiniteHermitian.FiniteHarmonicAudit,
    `RequestProject.FiniteHermitian.FiniteSpectralCutoff,
    `RequestProject.FiniteHermitian.HarmonicCohomology,
    `RequestProject.FiniteHermitian.HarmonicDecomposition,
    `RequestProject.FiniteHermitian.HarmonicDeterminant,
    `RequestProject.FiniteHermitian.HarmonicDeterminantAudit,
    `RequestProject.FiniteHermitian.OrthogonalBlocks,
    `RequestProject.FiniteHermitian.ScalarRegressions,
    `RequestProject.FiniteHermitian.SpectralBasisTransport,
    `RequestProject.Mumford.FiniteCoverTransport,
    `RequestProject.Mumford.GenericLine,
    `RequestProject.Mumford.GenericSectionAudit,
    `RequestProject.Mumford.GlobalMumford,
    `RequestProject.Mumford.MumZero,
    `RequestProject.Mumford.MumfordAudit,
    `RequestProject.Mumford.NodeCotangentDefect,
    `RequestProject.Mumford.NodeDefectAudit,
    `RequestProject.Mumford.RootDescent,
    `RequestProject.Mumford.SemistableBookkeeping,
    `RequestProject.ProjectiveFiniteness.EventualGlobalGeneration,
    `RequestProject.ProjectiveFiniteness.ModuleSections,
    `RequestProject.ProjectiveFiniteness.SerreVanishing,
    `RequestProject.ProjectiveFiniteness.SerreVanishingAudit,
    `RequestProject.ProjectiveFiniteness.TwistFunctor,
    `RequestProject.SerreLambda.ArithmeticSerreCanonicalAudit,
    `RequestProject.SerreLambda.ArithmeticSerreClass,
    `RequestProject.SerreLambda.ArithmeticSerreModelCoverCheckpointAudit,
    `RequestProject.SerreLambda.FiniteModelCodifferentTensor,
    `RequestProject.SerreLambda.IntegralDeterminantTransportAudit,
    `RequestProject.SerreLambda.IntegralDualDeterminantRegressions,
    `RequestProject.SerreLambda.P1AugmentationGlobalNormalization,
    `RequestProject.SerreLambda.P1AugmentationRoofColumnZero,
    `RequestProject.SerreLambda.P1AugmentationRoofComparison,
    `RequestProject.SerreLambda.P1AugmentationRoofCoordinates,
    `RequestProject.SerreLambda.P1AugmentationRoofReadback,
    `RequestProject.SerreLambda.P1AugmentationTotalCoordinates,
    `RequestProject.SerreLambda.P1AugmentationTotalIdentification,
    `RequestProject.SerreLambda.P1AugmentationTranspose,
    `RequestProject.SerreLambda.P1CanonicalAugmentationNormalization,
    `RequestProject.SerreLambda.P1CanonicalHarmonicTrace,
    `RequestProject.SerreLambda.P1CanonicalSerreLambdaNormalization,
    `RequestProject.SerreLambda.P1CanonicalSerreLambdaNormalizationAudit,
    `RequestProject.SerreLambda.P1CechSingleCoordinates,
    `RequestProject.SerreLambda.P1CechSingleMapCoordinates,
    `RequestProject.SerreLambda.P1DeterminantRetraction,
    `RequestProject.SerreLambda.P1FiniteTraceExtraction,
    `RequestProject.SerreLambda.P1GeometricRoofSection,
    `RequestProject.SerreLambda.P1GeometricRoofSectionCore,
    `RequestProject.SerreLambda.P1HarmonicCoordinateQuasiIso,
    `RequestProject.SerreLambda.P1HarmonicDeterminantReduction,
    `RequestProject.SerreLambda.P1HarmonicModelCoordinates,
    `RequestProject.SerreLambda.P1HarmonicTraceNormalization,
    `RequestProject.SerreLambda.P1OneColumnTrace,
    `RequestProject.SerreLambda.P1S3BAugmentationTrace,
    `RequestProject.SerreLambda.P1SerreAugmentationCycle,
    `RequestProject.SerreLambda.P1SerreCycleNormalization,
    `RequestProject.SerreLambda.P1SerreDegreeZeroNormalization,
    `RequestProject.SerreLambda.P1SerreGeometricSetup,
    `RequestProject.SerreLambda.P1SerreLambdaNormalization,
    `RequestProject.SerreLambda.P1SerreTargetComparison,
    `RequestProject.SerreLambda.P1TargetFrameNormalization,
    `RequestProject.SerreLambda.S3BSerreCodifferentAudit,
    `RequestProject.SerreLambda.S3BSerreCodifferentComparison,
    `RequestProject.SerreLambda.S3BSerreFiniteModelAudit,
    `RequestProject.SerreLambda.S3BSerreGeneratorNormalization,
    `RequestProject.SerreLambda.S3BSerreGeometricCodifferent
  ]
  let nonemptyExpected : Array Name := #[
    `RequestProject.Archimedean.AffineChartCoordinate,
    `RequestProject.Archimedean.AffineChartTransitions,
    `RequestProject.Archimedean.AffineComplexPoint,
    `RequestProject.Archimedean.AffineGeneratorPoint,
    `RequestProject.Archimedean.AffinePointRestriction,
    `RequestProject.Archimedean.AffinePointTensorTopology,
    `RequestProject.Archimedean.AffineSchemeChartRestriction,
    `RequestProject.Archimedean.AffineSchemePoint,
    `RequestProject.Archimedean.AffineSchemePresentationChart,
    `RequestProject.Archimedean.AffineSchemePresentationTransitions,
    `RequestProject.Archimedean.AffineSectionPresentation,
    `RequestProject.Archimedean.AlgebraicFibres,
    `RequestProject.Archimedean.AntiComplexTwoFormVanishing,
    `RequestProject.Archimedean.ChartExteriorDerivative,
    `RequestProject.Archimedean.ChartForms,
    `RequestProject.Archimedean.ChartRegularCurrent,
    `RequestProject.Archimedean.ChartStokes,
    `RequestProject.Archimedean.ChartWirtinger,
    `RequestProject.Archimedean.ChartWirtingerCovariance,
    `RequestProject.Archimedean.CommonPrincipalChartTransition,
    `RequestProject.Archimedean.CommonPrincipalPoint,
    `RequestProject.Archimedean.ComplexFibre01Coefficients,
    `RequestProject.Archimedean.ComplexFibreAffinePoints,
    `RequestProject.Archimedean.ComplexFibreBoundedCoordinates,
    `RequestProject.Archimedean.ComplexFibreChartCompatibility,
    `RequestProject.Archimedean.ComplexFibreChartSections,
    `RequestProject.Archimedean.ComplexFibreChartTensor,
    `RequestProject.Archimedean.ComplexFibreChartedSpace,
    `RequestProject.Archimedean.ComplexFibreChosenChart,
    `RequestProject.Archimedean.ComplexFibreCompact,
    `RequestProject.Archimedean.ComplexFibreCoordinateOverlaps,
    `RequestProject.Archimedean.ComplexFibreCountability,
    `RequestProject.Archimedean.ComplexFibreGlobalScalarDolbeault,
    `RequestProject.Archimedean.ComplexFibreGlobalTransitions,
    `RequestProject.Archimedean.ComplexFibreGradedScalarDolbeault,
    `RequestProject.Archimedean.ComplexFibreHausdorff,
    `RequestProject.Archimedean.ComplexFibreIsManifold,
    `RequestProject.Archimedean.ComplexFibreLocalChart,
    `RequestProject.Archimedean.ComplexFibreLocalCompactness,
    `RequestProject.Archimedean.ComplexFibrePointTopology,
    `RequestProject.Archimedean.ComplexFibreRegularChart,
    `RequestProject.Archimedean.ComplexFibreScalarDolbeault,
    `RequestProject.Archimedean.ComplexFibreSmoothPresentation,
    `RequestProject.Archimedean.ComplexFibreSmoothScalarDolbeault,
    `RequestProject.Archimedean.ComplexFibreWirtingerCovariance,
    `RequestProject.Archimedean.GlobalPointAffineTopology,
    `RequestProject.Archimedean.GlobalPointHausdorff,
    `RequestProject.Archimedean.GlobalSchemePoint,
    `RequestProject.Archimedean.ImplicitZeroSliceChart,
    `RequestProject.Archimedean.OriginalCurveSectionGeneration,
    `RequestProject.Archimedean.PolynomialComplementImplicit,
    `RequestProject.Archimedean.PolynomialDerivative,
    `RequestProject.Archimedean.PolynomialImplicit,
    `RequestProject.Archimedean.PolynomialJacobian,
    `RequestProject.Archimedean.PolynomialZeroLocusChart,
    `RequestProject.Archimedean.PresentationComplement,
    `RequestProject.Archimedean.PresentationPointHomeomorph,
    `RequestProject.Archimedean.PrincipalAffinePointEquiv,
    `RequestProject.Archimedean.PrincipalAffinePoints,
    `RequestProject.Archimedean.PrincipalChartAnalytic,
    `RequestProject.Archimedean.ProjectiveCoordinateGeneration,
    `RequestProject.Archimedean.ProjectiveSectionGeneration,
    `RequestProject.Archimedean.SmoothAffinePointPresentation,
    `RequestProject.Archimedean.SmoothAffinePresentation,
    `RequestProject.Archimedean.TestFunctionDerivative,
    `RequestProject.DRR.Divisor.AffineChartSections,
    `RequestProject.DRR.Divisor.ClosedUnitEpi,
    `RequestProject.DRR.Divisor.CurveCrossEffect,
    `RequestProject.DRR.Divisor.CurveSerreVanishing,
    `RequestProject.DRR.Divisor.Insertion,
    `RequestProject.DRR.Divisor.NormLine,
    `RequestProject.DRR.Divisor.NormLineProjective,
    `RequestProject.DRR.Divisor.NormLineTensor,
    `RequestProject.DRR.Divisor.NormMultiplicative,
    `RequestProject.DRR.Divisor.PositiveTwist,
    `RequestProject.DRR.Divisor.PullbackChart,
    `RequestProject.DRR.Divisor.SheafLambdaExact,
    `RequestProject.DRR.Divisor.TwistTensor,
    `RequestProject.DRR.LambdaExact,
    `RequestProject.FiniteHermitian.AcyclicNaturality,
    `RequestProject.FiniteHermitian.AcyclicTransport,
    `RequestProject.FiniteHermitian.CohomologyDeterminant,
    `RequestProject.FiniteHermitian.DeterminantLine,
    `RequestProject.FiniteHermitian.DeterminantMap,
    `RequestProject.FiniteHermitian.DeterminantSum,
    `RequestProject.FiniteHermitian.FiniteSpectralCutoff,
    `RequestProject.FiniteHermitian.HarmonicCohomology,
    `RequestProject.FiniteHermitian.HarmonicDecomposition,
    `RequestProject.FiniteHermitian.HarmonicDeterminant,
    `RequestProject.FiniteHermitian.OrthogonalBlocks,
    `RequestProject.FiniteHermitian.ScalarRegressions,
    `RequestProject.FiniteHermitian.SpectralBasisTransport,
    `RequestProject.Mumford.FiniteCoverTransport,
    `RequestProject.Mumford.GenericLine,
    `RequestProject.Mumford.GlobalMumford,
    `RequestProject.Mumford.MumZero,
    `RequestProject.Mumford.NodeCotangentDefect,
    `RequestProject.Mumford.RootDescent,
    `RequestProject.Mumford.SemistableBookkeeping,
    `RequestProject.ProjectiveFiniteness.EventualGlobalGeneration,
    `RequestProject.ProjectiveFiniteness.ModuleSections,
    `RequestProject.ProjectiveFiniteness.SerreVanishing,
    `RequestProject.ProjectiveFiniteness.TwistFunctor,
    `RequestProject.SerreLambda.ArithmeticSerreClass,
    `RequestProject.SerreLambda.FiniteModelCodifferentTensor,
    `RequestProject.SerreLambda.IntegralDualDeterminantRegressions,
    `RequestProject.SerreLambda.P1AugmentationGlobalNormalization,
    `RequestProject.SerreLambda.P1AugmentationRoofColumnZero,
    `RequestProject.SerreLambda.P1AugmentationRoofComparison,
    `RequestProject.SerreLambda.P1AugmentationRoofCoordinates,
    `RequestProject.SerreLambda.P1AugmentationRoofReadback,
    `RequestProject.SerreLambda.P1AugmentationTotalCoordinates,
    `RequestProject.SerreLambda.P1AugmentationTotalIdentification,
    `RequestProject.SerreLambda.P1AugmentationTranspose,
    `RequestProject.SerreLambda.P1CanonicalAugmentationNormalization,
    `RequestProject.SerreLambda.P1CanonicalHarmonicTrace,
    `RequestProject.SerreLambda.P1CanonicalSerreLambdaNormalization,
    `RequestProject.SerreLambda.P1CechSingleCoordinates,
    `RequestProject.SerreLambda.P1CechSingleMapCoordinates,
    `RequestProject.SerreLambda.P1DeterminantRetraction,
    `RequestProject.SerreLambda.P1FiniteTraceExtraction,
    `RequestProject.SerreLambda.P1GeometricRoofSection,
    `RequestProject.SerreLambda.P1GeometricRoofSectionCore,
    `RequestProject.SerreLambda.P1HarmonicCoordinateQuasiIso,
    `RequestProject.SerreLambda.P1HarmonicDeterminantReduction,
    `RequestProject.SerreLambda.P1HarmonicModelCoordinates,
    `RequestProject.SerreLambda.P1HarmonicTraceNormalization,
    `RequestProject.SerreLambda.P1OneColumnTrace,
    `RequestProject.SerreLambda.P1S3BAugmentationTrace,
    `RequestProject.SerreLambda.P1SerreAugmentationCycle,
    `RequestProject.SerreLambda.P1SerreCycleNormalization,
    `RequestProject.SerreLambda.P1SerreDegreeZeroNormalization,
    `RequestProject.SerreLambda.P1SerreGeometricSetup,
    `RequestProject.SerreLambda.P1SerreLambdaNormalization,
    `RequestProject.SerreLambda.P1SerreTargetComparison,
    `RequestProject.SerreLambda.P1TargetFrameNormalization,
    `RequestProject.SerreLambda.S3BSerreCodifferentComparison,
    `RequestProject.SerreLambda.S3BSerreGeneratorNormalization,
    `RequestProject.SerreLambda.S3BSerreGeometricCodifferent
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut indices : Std.HashMap Name Nat := {}
  for i in [:selectedModules.size] do
    indices := indices.insert selectedModules[i]! i
  let mut selected : Array (Name × Name) := #[]
  let mut counts : Array Nat := Array.replicate selectedModules.size 0
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.allImportedModuleNames[idx.toNat]!
      if let some selectedIdx := indices[modName]? then
        unless (env.checked.get.find? name).isSome do
          throwError m!"MERGE_AUDIT_MISSING_KERNEL_DECLARATION {name}"
        selected := selected.push (modName, name)
        counts := counts.set! selectedIdx (counts[selectedIdx]! + 1)
  for i in [:selectedModules.size] do
    if nonemptyExpected.contains selectedModules[i]! && counts[i]! == 0 then
      throwError m!"MERGE_AUDIT_EMPTY_IMPLEMENTATION {selectedModules[i]!}"
    logInfo m!"MERGE_AUDIT_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for (_, name) in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for (_, name) in selected do
    unless state.visited.contains name do
      throwError m!"MERGE_AUDIT_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"MERGE_AUDIT_UNEXPECTED_AXIOMS {unexpected.toList}"
  for (modName, name) in selected do
    logInfo m!"MERGE_AUDIT_DECLARATION {modName} {name}"
  logInfo m!"MERGE_AUDIT_AGGREGATE_AXIOMS {state.axioms.toList}"
  logInfo m!"MERGE_AUDIT_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"MERGE_AUDIT_TOTAL_DECLARATIONS {selected.size}"
  logInfo "MERGE_AUDIT_PASSED"

#check ArithCoh.FiniteHermitian.cohomologyDeterminantEquiv
#print axioms ArithCoh.FiniteHermitian.cohomologyDeterminantEquiv
#check ArithCoh.FiniteHermitian.cohomologyDeterminantEquiv_inverse_norm
#print axioms ArithCoh.FiniteHermitian.cohomologyDeterminantEquiv_inverse_norm
#check ArithCoh.FiniteHermitian.cohomologyDeterminantEquiv_basis_independent
#print axioms ArithCoh.FiniteHermitian.cohomologyDeterminantEquiv_basis_independent
#check ArithCoh.SerreLambda.SERRE_lambda
#print axioms ArithCoh.SerreLambda.SERRE_lambda
#check ArithCoh.Parshin.PrymProducerBridge.bicanonicalFractionalLine
#print axioms ArithCoh.Parshin.PrymProducerBridge.bicanonicalFractionalLine
#check ArithCoh.Parshin.PrymProducerBridge.rootFractionalLine
#print axioms ArithCoh.Parshin.PrymProducerBridge.rootFractionalLine
#check ArithCoh.Parshin.PrymProducerBridge.prymCorrectedLine_RR_degree
#print axioms ArithCoh.Parshin.PrymProducerBridge.prymCorrectedLine_RR_degree
#check ArithCoh.Parshin.PrymGramMetricAdapter.ofCohomologyBases
#print axioms ArithCoh.Parshin.PrymGramMetricAdapter.ofCohomologyBases
#check ArithCoh.Parshin.PrymGramMetricAdapter.withDeterminantCorrection_degree
#print axioms ArithCoh.Parshin.PrymGramMetricAdapter.withDeterminantCorrection_degree
