import RequestProject.Jorgenson.ForwardSpinPhysicalGeometricC2Dolbeault
import RequestProject.Jorgenson.ForwardSpinPhysicalGeometricC2DolbeaultCore
import RequestProject.Jorgenson.ForwardSpinPhysicalGeometricC2Linearity
import RequestProject.Jorgenson.ForwardSpinPhysicalGeometricDolbeaultFourierCoeff
import RequestProject.Jorgenson.ForwardSpinPhysicalGeometricDolbeaultFourierCoeffCore
import RequestProject.Jorgenson.ForwardSpinPhysicalGeometricDolbeaultL2
import RequestProject.Jorgenson.ForwardSpinPhysicalGeometricDolbeaultL2Core
import RequestProject.Jorgenson.ForwardSpinPhysicalGeometricPolynomialC2
import RequestProject.Jorgenson.ForwardSpinPhysicalGeometricPolynomialC2Core
import RequestProject.Jorgenson.ForwardSpinPhysicalOddAdjointSquare
import RequestProject.Jorgenson.ForwardSpinPhysicalOddFourierBasis
import RequestProject.Jorgenson.ForwardSpinPhysicalOddGeometricC2Closure
import RequestProject.Jorgenson.ForwardSpinPhysicalOddGeometricC2Core
import RequestProject.Jorgenson.ForwardSpinPhysicalOddGeometricClosure
import RequestProject.Jorgenson.ForwardSpinPhysicalOddGeometricModeCore
import RequestProject.Jorgenson.ForwardSpinPhysicalOddGeometricSpanClosure
import RequestProject.Jorgenson.ForwardSpinPhysicalOddGraphProjection
import RequestProject.Jorgenson.ForwardSpinPhysicalOddHilbertBasis
import RequestProject.Jorgenson.ForwardSpinPhysicalOddScalarDiagonal
import RequestProject.Jorgenson.ForwardSpinShiftedGaussianPoisson
import RequestProject.Jorgenson.ForwardSquareCompletedMellinEpstein
import RequestProject.Jorgenson.ForwardSquareCompletedMellinEpsteinCore
import RequestProject.Jorgenson.ForwardSquareCompletedMellinFinitePartEta
import RequestProject.Jorgenson.ForwardSquareCompletedMellinFinitePartEtaCore
import RequestProject.Jorgenson.ForwardSquareEpsteinFirstKroneckerLimit
import RequestProject.Jorgenson.ForwardSquareEpsteinFirstKroneckerLimitCore
import RequestProject.Jorgenson.ForwardSquareEpsteinLatticeEvenSplit
import RequestProject.Jorgenson.ForwardSquareEpsteinLatticeSummable
import RequestProject.Jorgenson.ForwardSquareEpsteinOriginalRowSplit
import RequestProject.Jorgenson.ForwardSquareEpsteinOriginalSpectrumIndex
import RequestProject.Jorgenson.ForwardSquareEpsteinOriginalSpectrumIndexCore
import RequestProject.Jorgenson.ForwardSquareEpsteinSpectralDirichletBridge
import RequestProject.Jorgenson.ForwardSquareEpsteinSpectralDirichletCore
import RequestProject.Jorgenson.ForwardSquareEpsteinSpectralSumCore
import RequestProject.Jorgenson.ForwardSquareEpsteinZetaRowIdentification
import RequestProject.Jorgenson.ForwardSquareEtaLambertBridge
import RequestProject.Jorgenson.ForwardSquareGaussianExpansion
import RequestProject.Jorgenson.ForwardSquareGaussianExpansionCore
import RequestProject.Jorgenson.ForwardSquareGaussianPoissonCore
import RequestProject.Jorgenson.ForwardSquareGeometricSpectralAnchor

open Lean Meta Elab Command

partial def sweepBad (env : Environment) (n : Name) : StateM (Std.HashMap Name Bool) Bool := do
  if let some b := (← get).get? n then return b
  modify (·.insert n false)
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let b ← match env.find? n with
    | some (.axiomInfo _) => pure (!allowed.contains n)
    | some ci =>
      let deps := ci.type.getUsedConstants ++ (match ci.value? with | some v => v.getUsedConstants | none => #[])
      deps.anyM (sweepBad env)
    | none => pure false
  modify (·.insert n b)
  return b

elab "#jorgenson_axiom_sweep" : command => do
  let env ← getEnv
  let mut total := 0
  let mut bad : Array Name := #[]
  let mut cache : Std.HashMap Name Bool := {}
  for (n, ci) in env.constants.toList do
    if (`ArithCoh.Jorgenson).isPrefixOf n && !n.isInternal then
      match ci with
      | .thmInfo _ | .defnInfo _ =>
        total := total + 1
        let (b, c) := (sweepBad env n).run cache
        cache := c
        if b then bad := bad.push n
      | _ => pure ()
  logInfo m!"JORGENSON_SWEEP total={total} violations={bad.size}"
  for n in bad do
    let axs ← liftCoreM (Lean.collectAxioms n)
    logInfo m!"VIOLATION {n} : {axs}"

#jorgenson_axiom_sweep
