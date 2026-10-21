/- Isolated axiom audit of the Mathlib-only slice (run with: lake env lean scripts/AuditIsolatedSlice.lean). -/
import Iut.Abc.Classical
import Iut.Abc.Counting.Basic
import Iut.Abc.Counting.E1
import Iut.Abc.Counting.Exponents
import Iut.Abc.Counting.Split
import Iut.Abc.Counting.V6
import Iut.Abc.FunctionFieldSzpiro
import Iut.Abc.P24Table
import Iut.Anabelian.Linear
import Iut.Anabelian.Model
import Iut.AutHolomorphic.Basic
import Iut.AutHolomorphic.Reconstruct
import Iut.Concrete.LocalConstruct.Haar
import Iut.Cor312.Container
import Iut.Cor312.ContainerHull
import Iut.Cor312.HolomorphicHull
import Iut.Cor312.LogVolume
import Iut.Cor312.PacketPresentation
import Iut.Cor312.Procession
import Iut.Cor312.RationalPlace
import Iut.Cor312.ThetaData.GlobalField
import Iut.Cor312.ThetaData.Places
import Iut.Cor312.ThetaData.PlacesOver
import Iut.Cor312.ThetaData.PointMap
import Iut.Cor312.ThetaData.QuadraticExtension
import Iut.Cor312.ThetaData.TwoTorsion
import Iut.Cor312.ThetaData.UltrametricSqrt
import Iut.Cor312.ThetaData.VariableChangePoint
import Iut.EtaleTheta.ArithEnv
import Iut.EtaleTheta.CyclotomicEnvelope
import Iut.EtaleTheta.CyclotomicRigidity
import Iut.EtaleTheta.DiscreteRigidity
import Iut.EtaleTheta.Heisenberg
import Iut.EtaleTheta.ModelAut
import Iut.EtaleTheta.ModelTower
import Iut.EtaleTheta.MonoTheta
import Iut.EtaleTheta.RigidSystems
import Iut.Frobenioid.Angular.Circle
import Iut.Frobenioid.BaseEquiv
import Iut.Frobenioid.Basic
import Iut.Frobenioid.Defs
import Iut.Frobenioid.Invariance
import Iut.Frobenioid.Model
import Iut.Frobenioid.ModelFrobenioid
import Iut.Frobenioid.ModelTypes
import Iut.Frobenioid.Props
import Iut.Frobenioid.TemperedBase
import Iut.Frobenioid.Thm51
import Iut.HodgeTheater.Bridge
import Iut.HodgeTheater.Gluing
import Iut.HodgeTheater.Labels
import Iut.HodgeTheater.PmBridge
import Iut.HodgeTheater.Procession
import Iut.Implication.PrimeSelection
import Iut.Multiradial.Spec
import Iut.NumberTheory.SixExponentials.Basic
import Iut.NumberTheory.SixExponentials.ExpPolyZeros
import Iut.NumberTheory.SixExponentials.InterpolationDeterminant
import Iut.NumberTheory.SixExponentials.LogPrimes
import Iut.Reconstruction.Cusp.Belyi
import Iut.Reconstruction.Cusp.CuspCentral
import Iut.Reconstruction.Cusp.Elliptic
import Iut.Reconstruction.Cusp.OutSemidirect
import Iut.Reconstruction.Cusp.Weights
import Iut.Reconstruction.GroupTheoretic
import Iut.Reconstruction.Transfer
import Iut.Reconstruction.Uchida.Basic
import Iut.Torsion.Count
import Iut.Torsion.Divisible
import Iut.Torsion.EDS
import Iut.Torsion.Identities
import Iut.Tower.IntegralModel
import Iut.Tower.IntegralTorsion
import Iut.Tower.QuotientBasis
import Iut.Tower.ReductionKernel
import Iut.Tower.SerreBound
import Iut.Tower.SerreCore
import Iut.Tripod.Legendre
import Iut.Tripod.SL2Generation
import Iut.Wall.BPS
import Iut4Sec1
open Lean Meta Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut bad : Array (Name × List Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    let some mod := env.getModuleIdxFor? c | continue
    let mn := env.header.moduleNames[mod.toNat]!
    unless (`Iut).isPrefixOf mn || (`Iut4Sec1).isPrefixOf mn do continue
    if c.isInternal then continue
    n := n + 1
    let axs ← liftCoreM <| Lean.collectAxioms c
    let extra := axs.toList.filter (fun a => !ok.contains a)
    unless extra.isEmpty do bad := bad.push (c, extra)
  logInfo m!"checked {n} declarations; nonstandard: {bad.size} {bad.toList.take 10}"
