import RequestProject.Jorgenson.ForwardActualPlumbing
import RequestProject.Jorgenson.ForwardActualThetaMetric
import RequestProject.Jorgenson.ForwardActualThetaTransfer
import RequestProject.Jorgenson.ForwardBiellipticModuli
import RequestProject.Jorgenson.ForwardBiellipticPeriodBasis
import RequestProject.Jorgenson.ForwardBiellipticQuotients
import RequestProject.Jorgenson.ForwardBiellipticSymplecticInvolution
import RequestProject.Jorgenson.ForwardCircleFourierDerivative
import RequestProject.Jorgenson.ForwardCollarLogPeriod
import RequestProject.Jorgenson.ForwardCollarRegular
import RequestProject.Jorgenson.ForwardComplexExpStability
import RequestProject.Jorgenson.ForwardDedekindEtaLogProduct
import RequestProject.Jorgenson.ForwardEllipticAllModuliRowTannery
import RequestProject.Jorgenson.ForwardEllipticAllScaleContinuumGamma
import RequestProject.Jorgenson.ForwardEllipticAllScaleRows
import RequestProject.Jorgenson.ForwardEllipticArakelovScalarDeterminant
import RequestProject.Jorgenson.ForwardEllipticAreaOneDualLattice
import RequestProject.Jorgenson.ForwardEllipticAreaOneMellinEpstein
import RequestProject.Jorgenson.ForwardEllipticAreaOneMellinFinitePart
import RequestProject.Jorgenson.ForwardEllipticAreaOneMellinFinitePartEta
import RequestProject.Jorgenson.ForwardEllipticAreaOneMellinScalingCore
import RequestProject.Jorgenson.ForwardEllipticAreaOneThetaMellin
import RequestProject.Jorgenson.ForwardEllipticAreaOneThetaMellinCore
import RequestProject.Jorgenson.ForwardEllipticAreaOneThetaPoisson
import RequestProject.Jorgenson.ForwardEllipticAreaOneThetaPoissonCore
import RequestProject.Jorgenson.ForwardEllipticAreaOneZetaDerivative
import RequestProject.Jorgenson.ForwardEllipticComplexLambert
import RequestProject.Jorgenson.ForwardEllipticComplexLambertEta
import RequestProject.Jorgenson.ForwardEllipticCotangentNome
import RequestProject.Jorgenson.ForwardEllipticEtaHarmonicCurvature
import RequestProject.Jorgenson.ForwardEllipticFractionalShiftBound
import RequestProject.Jorgenson.ForwardEllipticFractionalShiftContinuity
import RequestProject.Jorgenson.ForwardEllipticGeneralKroneckerRows
import RequestProject.Jorgenson.ForwardEllipticGeneralRowFinitePart
import RequestProject.Jorgenson.ForwardEllipticNormalizationInfinityChart
import RequestProject.Jorgenson.ForwardEllipticOriginalComplexEpstein
import RequestProject.Jorgenson.ForwardEllipticOriginalEpsteinFirstLimit
import RequestProject.Jorgenson.ForwardEllipticOriginalEpsteinSpectralIndex
import RequestProject.Jorgenson.ForwardEllipticOriginalEpsteinSplit
import RequestProject.Jorgenson.ForwardEllipticOriginalEpsteinSummable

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
