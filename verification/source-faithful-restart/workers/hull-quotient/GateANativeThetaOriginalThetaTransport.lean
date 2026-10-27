import GateANativeThetaOriginalEmbeddingContinuity
import ActualOriginalThetaQEvaluationAnalytic
import TateCurvesTheta.Kummer.ThetaValues

/-!
Source-only original theta transport along the SAME retained field map.
A mapped Tate parameter is constructed from derived contraction, NOT from a
false NormedAlgebra/isometry instance. Series transport uses derived continuity.
No source cover, global section, marked path, E or hJoint is identified here.
-/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalThetaTransport
open NumberField Iut.LocalConstruct TateCurvesTheta
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationPoints ActualOriginalThetaQEvaluationAnalytic
open GateANativeThetaOriginalEmbeddingBounds GateANativeThetaOriginalEmbeddingContinuity
universe u
variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.SourceFaithful.ThetaData h27) (w : Index h27 D) (hw : w ∈ D.VBad)
  (prime : Nat.Primes) [Fact (residueChar (D.V.sectFin w) = prime)]

/-- Literal original Tate parameter mapped to the SAME completed closure. -/
def mappedTate : TateParameter ℂ_[prime] where
  q := Units.map (baseFieldMap D (D.V.sectFin w) prime).toMonoidHom (localTate h27 D w hw).t.q
  norm_lt_one := baseFieldMap_contracts D (D.V.sectFin w) prime _
    (localTate h27 D w hw).t.norm_lt_one

/-- Literal original input unit transported by that same map. -/
def mappedUnit (u : (K h27 D w)ˣ) : ℂ_[prime]ˣ :=
  Units.map (baseFieldMap D (D.V.sectFin w) prime).toMonoidHom u

/-- Convergent theta-series transport is derived from actual field-map continuity. -/
theorem map_theta (u : (K h27 D w)ˣ) :
    baseFieldMap D (D.V.sectFin w) prime ((localTate h27 D w hw).t.theta u) =
      (mappedTate h27 D w hw prime).theta (mappedUnit h27 D w prime u) := by
  have hs := ((localTate h27 D w hw).t.thetaTerm_summable u).hasSum.map
    (baseFieldMap D (D.V.sectFin w) prime)
    (baseFieldMap_continuous D (D.V.sectFin w) prime)
  have hterm (k : ℤ) :
      baseFieldMap D (D.V.sectFin w) prime ((localTate h27 D w hw).t.thetaTerm u k) =
        (mappedTate h27 D w hw prime).thetaTerm (mappedUnit h27 D w prime u) k := by
    change baseFieldMap D (D.V.sectFin w) prime
        (((localTate h27 D w hw).t.q : K h27 D w) ^ thetaExp k * (u : K h27 D w) ^ k) =
      (baseFieldMap D (D.V.sectFin w) prime ((localTate h27 D w hw).t.q : K h27 D w)) ^
        thetaExp k * (baseFieldMap D (D.V.sectFin w) prime (u : K h27 D w)) ^ k
    rw [map_mul, map_zpow₀, map_zpow₀]
  have hsum : HasSum ((mappedTate h27 D w hw prime).thetaTerm (mappedUnit h27 D w prime u))
      (baseFieldMap D (D.V.sectFin w) prime ((localTate h27 D w hw).t.theta u)) := by
    simpa only [TateParameter.theta, Function.comp_def, hterm] using hs
  simpa only [TateParameter.theta] using hsum.tsum_eq.symm

theorem map_thetaOdd (u : (K h27 D w)ˣ) :
    baseFieldMap D (D.V.sectFin w) prime ((localTate h27 D w hw).t.thetaOdd u) =
      (mappedTate h27 D w hw prime).thetaOdd (mappedUnit h27 D w prime u) := by
  have hu : mappedUnit h27 D w prime (-(u ^ 2)) = -(mappedUnit h27 D w prime u) ^ 2 := by
    apply Units.ext
    change baseFieldMap D (D.V.sectFin w) prime (-((u : K h27 D w) ^ 2)) =
      -(baseFieldMap D (D.V.sectFin w) prime (u : K h27 D w)) ^ 2
    rw [map_neg, map_pow]
  rw [TateParameter.thetaOdd, map_mul, map_theta, TateParameter.thetaOdd, hu]
  rfl

/-- Literal original rawTheta, not a replacement scalar function. -/
theorem map_rawTheta (u : (K h27 D w)ˣ) :
    baseFieldMap D (D.V.sectFin w) prime (rawTheta h27 D w hw u) =
      (mappedTate h27 D w hw prime).thetaOdd (mappedUnit h27 D w prime u) :=
  map_thetaOdd h27 D w hw prime u

/-- Standard original normalization is transported with its exact denominator. -/
theorem map_normalizedTheta (tau u : (K h27 D w)ˣ) :
    baseFieldMap D (D.V.sectFin w) prime (normalizedTheta h27 D w hw tau u) =
      (mappedTate h27 D w hw prime).thetaOdd (mappedUnit h27 D w prime u) /
        (mappedTate h27 D w hw prime).thetaOdd (mappedUnit h27 D w prime tau) := by
  rw [normalizedTheta, map_div₀, map_rawTheta, map_rawTheta]

end Iut.SourceFaithful.GateANativeThetaOriginalThetaTransport
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalThetaTransport.mappedTate
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalThetaTransport.mappedUnit
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalThetaTransport.map_theta
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalThetaTransport.map_thetaOdd
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalThetaTransport.map_rawTheta
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalThetaTransport.map_normalizedTheta
