import GateANativeThetaOriginalAnalyticPartial
import GateANativeThetaOriginalThetaTransport
import GateAFiniteThetaSourceProduct

/-! SOURCE ONLY. Actual original node cusp value, including its boundary factors,
Euler constant and monomial. No canonical source s1, cover, marked fibre or E is
identified by this local calculation. The r-node is not the division r^ell node. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalCuspEvaluation
open NumberField Iut.LocalConstruct FormalSpectrum TateCurvesTheta
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationPoints ActualNativeTateBase GateASourceConstTower.Actual
open GateANativeThetaCompletedIntegers GateANativeThetaSourceIntegerMap
open GateANativeThetaOriginalNodeEvaluation GateANativeThetaOriginalMarkedCoordinate
open GateANativeThetaOriginalEmbeddingBounds GateANativeThetaOriginalThetaTransport
open GateANativeThetaOriginalAnalyticPartial GateANativeThetaOriginalScalarSpecialization
open GateACuspThetaLimit GateANodeCuspTheta GateAFiniteThetaSourceProduct
universe u
variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (prime : Nat.Primes) [Fact (residueChar (D.V.sectFin w) = prime)]
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1)

def originalCuspValue (j : ℕ) : ℂ_[prime] :=
  (originalNodeEval h27 D htwo w hw hb prime z tau htau j
    (nodeCuspTheta (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
      (parameter D (D.V.sectFin w) htwo hb) (parameter_mem D (D.V.sectFin w) htwo hb)
      (twoEll_pos D)) : CompletedIntegers prime)

/-- Full literal cusp value, not merely its adic correction. -/
theorem originalCuspValue_eq (j : ℕ) :
    originalCuspValue h27 D htwo w hw hb prime z tau htau j =
      analyticCusp (mappedTate h27 D w hw prime)
        ((mappedUnit h27 D w prime (originalChartUnit h27 D htwo w z tau j)) ^ (2 * D.ℓ)) := by
  let U := mappedUnit h27 D w prime (originalChartUnit h27 D htwo w z tau j)
  let φ := (NormedField.valuation (K := ℂ_[prime])).valuationSubring.subtype.comp
    (originalNodeEval h27 D htwo w hw hb prime z tau htau j)
  have hxval : baseFieldMap D (D.V.sectFin w) prime (fixedChartX h27 D htwo w z tau j) =
      (U : ℂ_[prime]) := by
    exact congrArg (baseFieldMap D (D.V.sectFin w) prime)
      (originalChartUnit_val h27 D htwo w z tau j).symm
  have hx : φ (overlapX (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
      (parameter D (D.V.sectFin w) htwo hb)) = (U : ℂ_[prime]) := by
    change ((originalNodeEval h27 D htwo w hw hb prime z tau htau j
      (overlapX _ _ _) : CompletedIntegers prime) : ℂ_[prime]) = _
    rw [originalNodeEval_X]
    exact (baseFieldMap_integer D (D.V.sectFin w) prime
      (fixedChartIntegerX h27 D htwo w z tau htau hw hb j)).symm.trans hxval
  have hy : φ (overlapY (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
      (parameter D (D.V.sectFin w) htwo hb)) =
      baseFieldMap D (D.V.sectFin w) prime (Iut.qrootOf D (D.V.sectFin w)) / (U : ℂ_[prime]) := by
    change ((originalNodeEval h27 D htwo w hw hb prime z tau htau j
      (overlapY _ _ _) : CompletedIntegers prime) : ℂ_[prime]) = _
    rw [originalNodeEval_Y]
    rw [← baseFieldMap_integer]
    change baseFieldMap D (D.V.sectFin w) prime (fixedChartY h27 D htwo w z tau j) = _
    rw [fixedChartY, map_div₀, hxval]
  have hc : φ (nodeThetaCorrection (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
      (parameter D (D.V.sectFin w) htwo hb) (parameter_mem D (D.V.sectFin w) htwo hb)
      (twoEll_pos D)) = analyticCorrection (mappedTate h27 D w hw prime) (U^(2*D.ℓ)) :=
    evaluatedCorrection_eq_analytic h27 D htwo w hw hb prime z tau htau j
  change φ (nodeCuspTheta _ _ _ _ _) = analyticCusp (mappedTate h27 D w hw prime) (U^(2*D.ℓ))
  change φ (((overlapX _ _ _)^(2*D.ℓ)-1) * ((overlapY _ _ _)^(2*D.ℓ)-1) *
      nodeThetaCorrection _ _ _ _ _) = _
  simp only [map_mul, map_sub, map_pow, map_one, hx, hy, hc]
  unfold analyticCusp
  rw [div_pow, mapped_parameter_power h27 D htwo w hw hb prime z]
  simp only [Units.val_pow_eq_pow_val, div_eq_mul_inv]

/-- Mandatory Euler and source monomial factors, multiplied rather than canceled. -/
theorem originalCuspValue_euler (j : ℕ) :
    (mappedTate h27 D w hw prime).thetaProdFactor (-((mappedTate h27 D w hw prime).q : ℂ_[prime])) *
      originalCuspValue h27 D htwo w hw hb prime z tau htau j =
    -((mappedUnit h27 D w prime (originalChartUnit h27 D htwo w z tau j) : ℂ_[prime]) ^ D.ℓ) *
      baseFieldMap D (D.V.sectFin w) prime
        (ActualOriginalThetaQEvaluationAnalytic.rawTheta h27 D w hw
          ((originalChartUnit h27 D htwo w z tau j) ^ D.ℓ)) := by
  rw [originalCuspValue_eq, actual_power_cusp_product]
  have hu : mappedUnit h27 D w prime ((originalChartUnit h27 D htwo w z tau j)^D.ℓ) =
      (mappedUnit h27 D w prime (originalChartUnit h27 D htwo w z tau j))^D.ℓ := by
    exact map_pow (Units.map (baseFieldMap D (D.V.sectFin w) prime).toMonoidHom) _ _
  rw [← hu, ← map_rawTheta]

end Iut.SourceFaithful.GateANativeThetaOriginalCuspEvaluation
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalCuspEvaluation.originalCuspValue
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalCuspEvaluation.originalCuspValue_eq
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalCuspEvaluation.originalCuspValue_euler
