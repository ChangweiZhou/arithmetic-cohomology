import GateANativeThetaOriginalFiniteProduct
import GateANativeThetaOriginalThetaTransport
import GateANativeThetaOriginalScalarSpecialization
import GateAFiniteThetaCompletedProduct

/-! SOURCE ONLY. Actual fixedell node finite products equal the analytic partial
products at the SAME original chart unit. This is local analytic identification,
not the original model/marked fibre or canonical E. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalAnalyticPartial
open NumberField Iut.LocalConstruct TateCurvesTheta
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationPoints ActualOriginalThetaQEvaluationAnalytic
open GateANativeThetaOriginalEmbeddingBounds GateANativeThetaOriginalThetaTransport
open GateANativeThetaOriginalMarkedCoordinate GateANativeThetaOriginalScalarSpecialization
open GateANativeThetaOriginalCorrectionLimit GateANativeThetaOriginalFiniteProduct
open GateAFiniteThetaCompletedProduct GateAOriginalScalarComparison
open ActualNativeTateBase GateANativeThetaOriginalNodeEvaluation GateANodeCuspTheta
open Filter
open scoped Topology
universe u
variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (prime : Nat.Primes) [Fact (residueChar (D.V.sectFin w) = prime)]
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1)

/-- Literal original kernel chart unit, with no replacement root. -/
def originalChartUnit (j : ℕ) : (K h27 D w)ˣ :=
  chartUnit D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau

include htwo hb z in
/-- The fixed original node parameter has the genuine original Tate power. -/
theorem mapped_parameter_power :
    baseFieldMap D (D.V.sectFin w) prime (Iut.qrootOf D (D.V.sectFin w)) ^ (2 * D.ℓ) =
      ((mappedTate h27 D w hw prime).q : ℂ_[prime]) := by
  rw [← map_pow]
  have hr : qrootUnit D htwo (D.V.sectFin w) ^ (2 * D.ℓ) = (localTate h27 D w hw).t.q :=
    z.property.symm.trans (original_root_power h27 D htwo w hw hb z)
  exact congrArg (baseFieldMap D (D.V.sectFin w) prime)
    (congrArg (fun v : (K h27 D w)ˣ => (v : K h27 D w)) hr)

/-- The actual finite specialized products, without assuming an infinite value. -/
theorem evaluatedPartial_eq_analyticPartial (j n : ℕ) :
    evaluatedPartial h27 D htwo w hw hb prime z tau htau j n =
      analyticPartial (mappedTate h27 D w hw prime)
        ((mappedUnit h27 D w prime (originalChartUnit h27 D htwo w z tau j)) ^ (2 * D.ℓ)) n := by
  rw [evaluatedPartial_eq, mapped_parameter_power h27 D htwo w hw hb prime z]
  unfold analyticPartial
  apply Finset.prod_congr rfl
  intro k hk
  have hx : ((mappedUnit h27 D w prime (originalChartUnit h27 D htwo w z tau j)) : ℂ_[prime]) =
      baseFieldMap D (D.V.sectFin w) prime (fixedChartX h27 D htwo w z tau j) := by
    exact congrArg (baseFieldMap D (D.V.sectFin w) prime)
      (originalChartUnit_val h27 D htwo w z tau j)
  simp only [Units.val_pow_eq_pow_val, hx, pow_succ, div_eq_mul_inv]
  ring

/-- The actual formal correction evaluated by the constructed map equals its analytic product.
This is local at the original fixedell point; no marked-cover association is inferred. -/
theorem evaluatedCorrection_eq_analytic (j : ℕ) :
    ((originalNodeEval h27 D htwo w hw hb prime z tau htau j
      (nodeThetaCorrection (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb) (parameter_mem D (D.V.sectFin w) htwo hb)
        (GateASourceConstTower.Actual.twoEll_pos D)) : GateANativeThetaCompletedIntegers.CompletedIntegers prime) : ℂ_[prime]) =
      GateAFiniteThetaSourceProduct.analyticCorrection (mappedTate h27 D w hw prime)
        ((mappedUnit h27 D w prime (originalChartUnit h27 D htwo w z tau j)) ^ (2 * D.ℓ)) := by
  apply tendsto_nhds_unique (evaluatedPartial_tendsto h27 D htwo w hw hb prime z tau htau j)
  have hs := analyticPartial_tendsto (mappedTate h27 D w hw prime)
    ((mappedUnit h27 D w prime (originalChartUnit h27 D htwo w z tau j)) ^ (2 * D.ℓ))
  convert hs using 1
  funext n
  exact evaluatedPartial_eq_analyticPartial h27 D htwo w hw hb prime z tau htau j n

end Iut.SourceFaithful.GateANativeThetaOriginalAnalyticPartial
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalAnalyticPartial.originalChartUnit
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalAnalyticPartial.mapped_parameter_power
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalAnalyticPartial.evaluatedPartial_eq_analyticPartial
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalAnalyticPartial.evaluatedCorrection_eq_analytic
