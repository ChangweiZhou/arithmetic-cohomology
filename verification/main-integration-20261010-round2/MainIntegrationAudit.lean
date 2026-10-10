import RequestProject.Archimedean.ComplexFibreLocalizedChartTestPairing
import RequestProject.Archimedean.ComplexFibreGlobalChartGraphLift
import RequestProject.Archimedean.ComplexFibreGlobalChartTestCoefficients
import RequestProject.Archimedean.ComplexFibreGlobalChartTestLinePairing
import RequestProject.Archimedean.ComplexFibreIntegratedFullOneHilbertBasis
import RequestProject.Archimedean.ComplexFibreIntegratedFullOneOperatorUniqueness
import RequestProject.Archimedean.ComplexFibreIntegratedFullOneSpectrum
import RequestProject.Archimedean.ComplexFibreIntegratedFullOneTraceLedger
import RequestProject.Archimedean.ComplexFibreIntegratedOneZeroEigenspace
import RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneEigenbasis
import RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneGram
import RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneOrthonormal
import RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneRangeBasis
import RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneSpectralSums
import RequestProject.Archimedean.WentworthFourierJump
import RequestProject.Archimedean.WentworthFourierTraceBound
import RequestProject.Archimedean.WentworthFourierTransferTraceBound
import RequestProject.Archimedean.WentworthHarmonicFiniteEnergy
import RequestProject.Archimedean.WentworthHarmonicFiniteGalerkin
import RequestProject.Archimedean.WentworthHarmonicGalerkinInverse
import RequestProject.Archimedean.WentworthInsertionTelescope
import RequestProject.Faltings
import RequestProject.Faltings.CycleProjection
import RequestProject.Faltings.EdgeSubdivision
import RequestProject.Faltings.GraphPoisson
import RequestProject.Faltings.GreenInsertion
import RequestProject.Faltings.GreenSymmetry
import RequestProject.Faltings.IntersectionMatrix
import RequestProject.Faltings.OneLoopDelta
import RequestProject.Faltings.RRVariation
import RequestProject.Faltings.SharedGraph
import RequestProject.Faltings.TentCorrection
import RequestProject.Faltings.TwoVertexGreen
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  unless !env.header.isModule do
    throwError "Audit must use private imports"
  let modules : Array Name := #[
    `RequestProject.Archimedean.ComplexFibreLocalizedChartTestPairing,
    `RequestProject.Archimedean.ComplexFibreGlobalChartGraphLift,
    `RequestProject.Archimedean.ComplexFibreGlobalChartTestCoefficients,
    `RequestProject.Archimedean.ComplexFibreGlobalChartTestLinePairing,
    `RequestProject.Archimedean.ComplexFibreIntegratedFullOneHilbertBasis,
    `RequestProject.Archimedean.ComplexFibreIntegratedFullOneOperatorUniqueness,
    `RequestProject.Archimedean.ComplexFibreIntegratedFullOneSpectrum,
    `RequestProject.Archimedean.ComplexFibreIntegratedFullOneTraceLedger,
    `RequestProject.Archimedean.ComplexFibreIntegratedOneZeroEigenspace,
    `RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneEigenbasis,
    `RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneGram,
    `RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneOrthonormal,
    `RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneRangeBasis,
    `RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneSpectralSums,
    `RequestProject.Archimedean.WentworthFourierJump,
    `RequestProject.Archimedean.WentworthFourierTraceBound,
    `RequestProject.Archimedean.WentworthFourierTransferTraceBound,
    `RequestProject.Archimedean.WentworthHarmonicFiniteEnergy,
    `RequestProject.Archimedean.WentworthHarmonicFiniteGalerkin,
    `RequestProject.Archimedean.WentworthHarmonicGalerkinInverse,
    `RequestProject.Archimedean.WentworthInsertionTelescope,
    `RequestProject.Faltings,
    `RequestProject.Faltings.CycleProjection,
    `RequestProject.Faltings.EdgeSubdivision,
    `RequestProject.Faltings.GraphPoisson,
    `RequestProject.Faltings.GreenInsertion,
    `RequestProject.Faltings.GreenSymmetry,
    `RequestProject.Faltings.IntersectionMatrix,
    `RequestProject.Faltings.OneLoopDelta,
    `RequestProject.Faltings.RRVariation,
    `RequestProject.Faltings.SharedGraph,
    `RequestProject.Faltings.TentCorrection,
    `RequestProject.Faltings.TwoVertexGreen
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
