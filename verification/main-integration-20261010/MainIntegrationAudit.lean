import RequestProject.Moduli.WeierstrassScheme
import RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneSpan
import RequestProject.Archimedean.ConstructedSpectralMetricCandidate
import RequestProject.Archimedean.M5ScalarLaplacian
import RequestProject.Archimedean.M5ScalarLaplacianAssembly
import RequestProject.Archimedean.QuillenHeatZeta
import RequestProject.Archimedean.QuillenHeatZeta_Lemma4
import RequestProject.Archimedean.ScalarLapAsm_Basic
import RequestProject.Archimedean.ScalarLapAsm_Ortho
import RequestProject.Archimedean.ScalarLapAsm_ZeroMean
import RequestProject.DRR.ArithmeticDRRIsometry
import RequestProject.DRR.ArithmeticDRRIsometry_Lemma6
import RequestProject.DRR.ArithmeticDRRIsometry_Lemma7
import RequestProject.Faltings.Calculus.ArithmeticSurface
import RequestProject.Faltings.CycleProjection
import RequestProject.Faltings.Degenerating.MetricDefectBridge_Defs
import RequestProject.Faltings.Degenerating.MetricDefectBridge_Lemma1
import RequestProject.Faltings.SharedGraph
import RequestProject.Faltings.TentCorrection
import RequestProject.Mumford.AffineDiagonalGeometry
import RequestProject.Mumford.AffineLineDiagonal
import RequestProject.Mumford.AffineLineProductCoordinates
import RequestProject.Mumford.AtlasCechQuasiIso
import RequestProject.Mumford.AtlasCechTotal
import RequestProject.Mumford.AtlasFiniteModel
import RequestProject.Mumford.AtlasFiniteTensor
import RequestProject.Mumford.AtlasTensorDeterminantModel
import RequestProject.Mumford.AtlasTensorRectangle
import RequestProject.Mumford.CechTensorTotal
import RequestProject.Mumford.CurveTensorDeterminant
import RequestProject.Mumford.CurveTensorFunctor
import RequestProject.Mumford.CurveTensorInvariantHomotopy
import RequestProject.Mumford.CurveTensorKoszulSwap
import RequestProject.Mumford.CurveTensorTotalIso
import RequestProject.Mumford.DoubleCechAugmented
import RequestProject.Mumford.DoubleCechBottomExact
import RequestProject.Mumford.DoubleCechExtAcyclic
import RequestProject.Mumford.DoubleCechExtComparison
import RequestProject.Mumford.DoubleCechFreeChain
import RequestProject.Mumford.DoubleCechFreeDifferential
import RequestProject.Mumford.DoubleCechFreeResolution
import RequestProject.Mumford.DoubleCechInjectiveRows
import RequestProject.Mumford.DoubleCechInjectiveTotal
import RequestProject.Mumford.DoubleCechTotalBoundary
import RequestProject.Mumford.ExternalTensorAffineIso
import RequestProject.Mumford.ExternalTensorBalanced
import RequestProject.Mumford.ExternalTensorOpenIso
import RequestProject.Mumford.ExternalTensorSections
import RequestProject.Mumford.FiniteBicomplexAcyclic
import RequestProject.Mumford.FiniteBicomplexQuasiIso
import RequestProject.Mumford.FiniteTensorCohomology
import RequestProject.Mumford.FlatTensorRows
import RequestProject.Mumford.FourTermDeterminantCoordinates
import RequestProject.Mumford.GeometricExtensionCocycle
import RequestProject.Mumford.GeometricExtensionComparison
import RequestProject.Mumford.GeometricExtensionQuasiIso
import RequestProject.Mumford.KProjectiveCocycleLift
import RequestProject.Mumford.NatBicomplexCoordinates
import RequestProject.Mumford.NatBicomplexDifferentialCoordinates
import RequestProject.Mumford.NatZTensorComparison
import RequestProject.Mumford.PlaneAdjunctionBaseChange
import RequestProject.Mumford.PlaneAdjunctionIsomorphism
import RequestProject.Mumford.PlaneAdjunctionWedge
import RequestProject.Mumford.PlaneChartAdjunction
import RequestProject.Mumford.PlaneDiagonalCartier
import RequestProject.Mumford.PlaneDiagonalClosedImmersion
import RequestProject.Mumford.PlaneDiagonalConormalBaseChange
import RequestProject.Mumford.PlaneDiagonalConormalDifferentials
import RequestProject.Mumford.PlaneDiagonalConormalSwap
import RequestProject.Mumford.PlaneDiagonalCoordinates
import RequestProject.Mumford.PlaneDiagonalDerivativeChart
import RequestProject.Mumford.PlaneDiagonalLocalModel
import RequestProject.Mumford.PlaneDiagonalScheme
import RequestProject.Mumford.PlaneResidueBaseChange
import RequestProject.Mumford.PlaneSmoothAdjunction
import RequestProject.Mumford.PlaneSmoothJacobian
import RequestProject.Mumford.PlaneSmoothNormalization
import RequestProject.Mumford.PlaneUnimodularResidue
import RequestProject.Mumford.PrincipalConormalFrame
import RequestProject.Mumford.ProductAffineCharts
import RequestProject.Mumford.ProductCechComparison
import RequestProject.Mumford.ProductCechGeometry
import RequestProject.Mumford.ProductCechSwap
import RequestProject.Mumford.ProductCechTermIso
import RequestProject.Mumford.ProductDoubleCohomology
import RequestProject.Mumford.ProductDoubleFreeCoordinates
import RequestProject.Mumford.ProductDoubleFreeDifferential
import RequestProject.Mumford.ProductDoubleFreeScalars
import RequestProject.Mumford.ProductFactorSwapGeometry
import RequestProject.Mumford.SheafTensorSymmetry
import RequestProject.Mumford.SurfaceAcyclicConeDeterminant
import RequestProject.Mumford.SurfaceCartierIntersection
import RequestProject.Mumford.SurfaceCartierPoint
import RequestProject.Mumford.SurfaceCartierRestriction
import RequestProject.Mumford.SurfaceConeDeterminantHomotopy
import RequestProject.Mumford.SurfaceConeHomotopy
import RequestProject.Mumford.SurfaceFiniteCochain
import RequestProject.Mumford.SurfaceFiniteDeterminantModel
import RequestProject.Mumford.SurfaceFiniteModel
import RequestProject.Mumford.SurfaceFourthDifference
import RequestProject.Mumford.SurfaceGeometricDeterminantTransport
import RequestProject.Mumford.SurfaceGeometricModelComparison
import RequestProject.Mumford.SurfaceProjectiveComparison
import RequestProject.Mumford.SurfaceThreeTermComparison
import RequestProject.Mumford.SymmetricSquareAffineCover
import RequestProject.Mumford.SymmetricSquareAntiLine
import RequestProject.Mumford.SymmetricSquareChart
import RequestProject.Mumford.SymmetricSquareIntegralCocycle
import RequestProject.Mumford.SymmetricSquareIntegralDiagonal
import RequestProject.Mumford.SymmetricSquareIntegralQuotient
import RequestProject.Mumford.SymmetricSquareIntegralSheaf
import RequestProject.Mumford.SymmetricSquareIntegralTransitions
import RequestProject.Mumford.TensorDeterminantCharacter
import RequestProject.Mumford.TensorDeterminantNaturality
import RequestProject.Mumford.TensorTotalLeftQuasiIso
import RequestProject.Mumford.TensorTotalQuasiIso
import RequestProject.Mumford.TwistedExtensionCochain
import RequestProject.PNSerreDuality.CechOrientation
import RequestProject.PNSerreDuality.CoefficientPairing
import RequestProject.PNSerreDuality.TraceEquivalence
import RequestProject.PNSerreDuality.TwoCoverResolution
import RequestProject.RelativeCanonical.ArithmeticChartAdjunction
import RequestProject.RelativeCanonical.HypersurfaceConormal
import RequestProject.RelativeCanonical.HypersurfaceDeterminant
import RequestProject.RelativeCanonical.IdentityAdjunction
import RequestProject.RelativeCanonical.LocalAdjunction
import RequestProject.RelativeCanonical.LocalRegressions
import RequestProject.RelativeCanonical.ZeroCodimension

open Lean Elab Command
set_option maxHeartbeats 0



run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "MAIN_INTEGRATION_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneSpan,
    `RequestProject.Archimedean.ConstructedSpectralMetricCandidate,
    `RequestProject.Archimedean.M5ScalarLaplacian,
    `RequestProject.Archimedean.M5ScalarLaplacianAssembly,
    `RequestProject.Archimedean.QuillenHeatZeta,
    `RequestProject.Archimedean.QuillenHeatZeta_Lemma4,
    `RequestProject.Archimedean.ScalarLapAsm_Basic,
    `RequestProject.Archimedean.ScalarLapAsm_Ortho,
    `RequestProject.Archimedean.ScalarLapAsm_ZeroMean,
    `RequestProject.DRR.ArithmeticDRRIsometry,
    `RequestProject.DRR.ArithmeticDRRIsometry_Lemma6,
    `RequestProject.DRR.ArithmeticDRRIsometry_Lemma7,
    `RequestProject.Faltings.Calculus.ArithmeticSurface,
    `RequestProject.Faltings.CycleProjection,
    `RequestProject.Faltings.Degenerating.MetricDefectBridge_Defs,
    `RequestProject.Faltings.Degenerating.MetricDefectBridge_Lemma1,
    `RequestProject.Faltings.SharedGraph,
    `RequestProject.Faltings.TentCorrection,
    `RequestProject.Mumford.AffineDiagonalGeometry,
    `RequestProject.Mumford.AffineLineDiagonal,
    `RequestProject.Mumford.AffineLineProductCoordinates,
    `RequestProject.Mumford.AtlasCechQuasiIso,
    `RequestProject.Mumford.AtlasCechTotal,
    `RequestProject.Mumford.AtlasFiniteModel,
    `RequestProject.Mumford.AtlasFiniteTensor,
    `RequestProject.Mumford.AtlasTensorDeterminantModel,
    `RequestProject.Mumford.AtlasTensorRectangle,
    `RequestProject.Mumford.CechTensorTotal,
    `RequestProject.Mumford.CurveTensorDeterminant,
    `RequestProject.Mumford.CurveTensorFunctor,
    `RequestProject.Mumford.CurveTensorInvariantHomotopy,
    `RequestProject.Mumford.CurveTensorKoszulSwap,
    `RequestProject.Mumford.CurveTensorTotalIso,
    `RequestProject.Mumford.DoubleCechAugmented,
    `RequestProject.Mumford.DoubleCechBottomExact,
    `RequestProject.Mumford.DoubleCechExtAcyclic,
    `RequestProject.Mumford.DoubleCechExtComparison,
    `RequestProject.Mumford.DoubleCechFreeChain,
    `RequestProject.Mumford.DoubleCechFreeDifferential,
    `RequestProject.Mumford.DoubleCechFreeResolution,
    `RequestProject.Mumford.DoubleCechInjectiveRows,
    `RequestProject.Mumford.DoubleCechInjectiveTotal,
    `RequestProject.Mumford.DoubleCechTotalBoundary,
    `RequestProject.Mumford.ExternalTensorAffineIso,
    `RequestProject.Mumford.ExternalTensorBalanced,
    `RequestProject.Mumford.ExternalTensorOpenIso,
    `RequestProject.Mumford.ExternalTensorSections,
    `RequestProject.Mumford.FiniteBicomplexAcyclic,
    `RequestProject.Mumford.FiniteBicomplexQuasiIso,
    `RequestProject.Mumford.FiniteTensorCohomology,
    `RequestProject.Mumford.FlatTensorRows,
    `RequestProject.Mumford.FourTermDeterminantCoordinates,
    `RequestProject.Mumford.GeometricExtensionCocycle,
    `RequestProject.Mumford.GeometricExtensionComparison,
    `RequestProject.Mumford.GeometricExtensionQuasiIso,
    `RequestProject.Mumford.KProjectiveCocycleLift,
    `RequestProject.Mumford.NatBicomplexCoordinates,
    `RequestProject.Mumford.NatBicomplexDifferentialCoordinates,
    `RequestProject.Mumford.NatZTensorComparison,
    `RequestProject.Mumford.PlaneAdjunctionBaseChange,
    `RequestProject.Mumford.PlaneAdjunctionIsomorphism,
    `RequestProject.Mumford.PlaneAdjunctionWedge,
    `RequestProject.Mumford.PlaneChartAdjunction,
    `RequestProject.Mumford.PlaneDiagonalCartier,
    `RequestProject.Mumford.PlaneDiagonalClosedImmersion,
    `RequestProject.Mumford.PlaneDiagonalConormalBaseChange,
    `RequestProject.Mumford.PlaneDiagonalConormalDifferentials,
    `RequestProject.Mumford.PlaneDiagonalConormalSwap,
    `RequestProject.Mumford.PlaneDiagonalCoordinates,
    `RequestProject.Mumford.PlaneDiagonalDerivativeChart,
    `RequestProject.Mumford.PlaneDiagonalLocalModel,
    `RequestProject.Mumford.PlaneDiagonalScheme,
    `RequestProject.Mumford.PlaneResidueBaseChange,
    `RequestProject.Mumford.PlaneSmoothAdjunction,
    `RequestProject.Mumford.PlaneSmoothJacobian,
    `RequestProject.Mumford.PlaneSmoothNormalization,
    `RequestProject.Mumford.PlaneUnimodularResidue,
    `RequestProject.Mumford.PrincipalConormalFrame,
    `RequestProject.Mumford.ProductAffineCharts,
    `RequestProject.Mumford.ProductCechComparison,
    `RequestProject.Mumford.ProductCechGeometry,
    `RequestProject.Mumford.ProductCechSwap,
    `RequestProject.Mumford.ProductCechTermIso,
    `RequestProject.Mumford.ProductDoubleCohomology,
    `RequestProject.Mumford.ProductDoubleFreeCoordinates,
    `RequestProject.Mumford.ProductDoubleFreeDifferential,
    `RequestProject.Mumford.ProductDoubleFreeScalars,
    `RequestProject.Mumford.ProductFactorSwapGeometry,
    `RequestProject.Mumford.SheafTensorSymmetry,
    `RequestProject.Mumford.SurfaceAcyclicConeDeterminant,
    `RequestProject.Mumford.SurfaceCartierIntersection,
    `RequestProject.Mumford.SurfaceCartierPoint,
    `RequestProject.Mumford.SurfaceCartierRestriction,
    `RequestProject.Mumford.SurfaceConeDeterminantHomotopy,
    `RequestProject.Mumford.SurfaceConeHomotopy,
    `RequestProject.Mumford.SurfaceFiniteCochain,
    `RequestProject.Mumford.SurfaceFiniteDeterminantModel,
    `RequestProject.Mumford.SurfaceFiniteModel,
    `RequestProject.Mumford.SurfaceFourthDifference,
    `RequestProject.Mumford.SurfaceGeometricDeterminantTransport,
    `RequestProject.Mumford.SurfaceGeometricModelComparison,
    `RequestProject.Mumford.SurfaceProjectiveComparison,
    `RequestProject.Mumford.SurfaceThreeTermComparison,
    `RequestProject.Mumford.SymmetricSquareAffineCover,
    `RequestProject.Mumford.SymmetricSquareAntiLine,
    `RequestProject.Mumford.SymmetricSquareChart,
    `RequestProject.Mumford.SymmetricSquareIntegralCocycle,
    `RequestProject.Mumford.SymmetricSquareIntegralDiagonal,
    `RequestProject.Mumford.SymmetricSquareIntegralQuotient,
    `RequestProject.Mumford.SymmetricSquareIntegralSheaf,
    `RequestProject.Mumford.SymmetricSquareIntegralTransitions,
    `RequestProject.Mumford.TensorDeterminantCharacter,
    `RequestProject.Mumford.TensorDeterminantNaturality,
    `RequestProject.Mumford.TensorTotalLeftQuasiIso,
    `RequestProject.Mumford.TensorTotalQuasiIso,
    `RequestProject.Mumford.TwistedExtensionCochain,
    `RequestProject.PNSerreDuality.CechOrientation,
    `RequestProject.PNSerreDuality.CoefficientPairing,
    `RequestProject.PNSerreDuality.TraceEquivalence,
    `RequestProject.PNSerreDuality.TwoCoverResolution,
    `RequestProject.RelativeCanonical.ArithmeticChartAdjunction,
    `RequestProject.RelativeCanonical.HypersurfaceConormal,
    `RequestProject.RelativeCanonical.HypersurfaceDeterminant,
    `RequestProject.RelativeCanonical.IdentityAdjunction,
    `RequestProject.RelativeCanonical.LocalAdjunction,
    `RequestProject.RelativeCanonical.LocalRegressions,
    `RequestProject.RelativeCanonical.ZeroCodimension
    , `RequestProject.Moduli.WeierstrassScheme
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts := Array.replicate modules.size 0
  let mut selected : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let moduleName := env.allImportedModuleNames[idx.toNat]!
      for i in [:modules.size] do
        if moduleName == modules[i]! then
          unless (env.checked.get.find? name).isSome do
            throwError m!"MAIN_INTEGRATION_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    logInfo m!"MAIN_INTEGRATION_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"MAIN_INTEGRATION_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"MAIN_INTEGRATION_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"MAIN_INTEGRATION_AXIOMS {state.axioms.toList}"
  logInfo m!"MAIN_INTEGRATION_TOTAL_DECLARATIONS {selected.size}"
  logInfo "MAIN_INTEGRATION_KERNEL_PASSED"
