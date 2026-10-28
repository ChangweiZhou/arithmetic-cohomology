import RequestProject.Jorgenson.ForwardEllipticOriginalIntegerShift
import RequestProject.Jorgenson.ForwardEllipticOriginalRowEta
import RequestProject.Jorgenson.ForwardEllipticOriginalRowEtaLimit
import RequestProject.Jorgenson.ForwardEllipticOriginalSpectrumQuadratic
import RequestProject.Jorgenson.ForwardEllipticOriginalSpectrumQuadraticCore
import RequestProject.Jorgenson.ForwardEllipticPeriodCore
import RequestProject.Jorgenson.ForwardEllipticPoleClearedContinuation
import RequestProject.Jorgenson.ForwardEllipticRawScalarDeterminantEta
import RequestProject.Jorgenson.ForwardEllipticScaledGammaPole
import RequestProject.Jorgenson.ForwardEllipticShiftedCotangentRow
import RequestProject.Jorgenson.ForwardEllipticThirdKindAutomorphy
import RequestProject.Jorgenson.ForwardEllipticThirdKindConnection
import RequestProject.Jorgenson.ForwardFayDeterminant
import RequestProject.Jorgenson.ForwardFiniteGaussianPoisson
import RequestProject.Jorgenson.ForwardFiniteJetEndpoint
import RequestProject.Jorgenson.ForwardFiniteLatticeGaussian
import RequestProject.Jorgenson.ForwardFiniteLatticeGaussianCore
import RequestProject.Jorgenson.ForwardFinitePeriodCoercivity
import RequestProject.Jorgenson.ForwardFinitePositiveCoercivity
import RequestProject.Jorgenson.ForwardFinitePositiveDeterminant
import RequestProject.Jorgenson.ForwardFiniteThetaDomination
import RequestProject.Jorgenson.ForwardFiniteThetaNonvanishing
import RequestProject.Jorgenson.ForwardFiniteThetaOneNode
import RequestProject.Jorgenson.ForwardFiniteThetaPolarization
import RequestProject.Jorgenson.ForwardFlatTorusAreaCoordinates
import RequestProject.Jorgenson.ForwardFlatTorusCellMeasure
import RequestProject.Jorgenson.ForwardFlatTorusClosedLaplacian
import RequestProject.Jorgenson.ForwardFlatTorusComplexC2
import RequestProject.Jorgenson.ForwardFlatTorusComplexC2Inverse
import RequestProject.Jorgenson.ForwardFlatTorusComplexClosed
import RequestProject.Jorgenson.ForwardFlatTorusComplexGraph
import RequestProject.Jorgenson.ForwardFlatTorusComplexHomeomorph
import RequestProject.Jorgenson.ForwardFlatTorusComplexL2
import RequestProject.Jorgenson.ForwardFlatTorusComplexL2Continuous
import RequestProject.Jorgenson.ForwardFlatTorusComplexQuotient
import RequestProject.Jorgenson.ForwardFlatTorusComplexSpectrum
import RequestProject.Jorgenson.ForwardFlatTorusDifferentialPolynomial
import RequestProject.Jorgenson.ForwardFlatTorusFourierBasis
import RequestProject.Jorgenson.ForwardFlatTorusFourierDerivatives
import RequestProject.Jorgenson.ForwardFlatTorusFourierFubini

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
