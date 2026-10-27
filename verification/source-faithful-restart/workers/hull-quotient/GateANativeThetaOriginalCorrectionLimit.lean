import GateANativeThetaOriginalCorrectionTransport
import GateAFiniteThetaCompletedProduct

/-! Source-only exact-image-ideal limit for the CONSTRUCTED original node map.
The ideal generator controls the error bound; it is NOT identified with the
original node parameter. No analytic value, marking, model or action is assumed. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalCorrectionLimit
open NumberField Iut.LocalConstruct FormalSpectrum
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationPoints ActualNativeTateBase GateASourceConstTower.Actual
open GateANativeThetaCompletedIntegers GateANativeThetaSourceIntegerMap
open GateANativeThetaSourceIdeal GateANativeThetaOriginalNodeEvaluation
open GateANativeThetaOriginalCorrectionTransport GateACuspThetaLimit GateANodeCuspTheta
open Filter
open scoped Topology
universe u
variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (prime : Nat.Primes) [Fact (residueChar (D.V.sectFin w) = prime)]
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1)

/-- Literal finite products at the already constructed ORIGINAL integer point. -/
def evaluatedPartial (j n : ℕ) : ℂ_[prime] :=
  (partialCorrection (integerPoint h27 D htwo w hw hb prime z tau htau j 0)
    (integerPoint h27 D htwo w hw hb prime z tau htau j 1)
    (originalIntegerMap D (D.V.sectFin w) prime (parameter D (D.V.sectFin w) htwo hb))
    (2 * D.ℓ) n : CompletedIntegers prime)

/-- Actual evaluated formal correction is the norm limit, using the EXACT image ideal. -/
theorem evaluatedPartial_tendsto (j : ℕ) :
    Tendsto (evaluatedPartial h27 D htwo w hw hb prime z tau htau j) atTop
      (𝓝 ((originalNodeEval h27 D htwo w hw hb prime z tau htau j
        (nodeThetaCorrection (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
          (parameter D (D.V.sectFin w) htwo hb) (parameter_mem D (D.V.sectFin w) htwo hb)
          (twoEll_pos D)) : CompletedIntegers prime) : ℂ_[prime])) := by
  rw [map_actualCorrection]
  let J := imageIdeal D (D.V.sectFin w) prime htwo hb (originalLevel h27 D)
  let g := imageGenerator D (D.V.sectFin w) prime htwo hb (originalLevel h27 D)
  letI := imageIdeal_adicComplete D (D.V.sectFin w) prime htwo hb (originalLevel h27 D)
  obtain ⟨hpos, hlt⟩ := imageGenerator_norm D (D.V.sectFin w) prime htwo hb (originalLevel h27 D)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hlt
  refine ⟨n, ?_⟩
  intro m hm
  have herr := thetaCorrection_spec J
    (integerPoint h27 D htwo w hw hb prime z tau htau j 0)
    (integerPoint h27 D htwo w hw hb prime z tau htau j 1)
    (originalIntegerMap D (D.V.sectFin w) prime (parameter D (D.V.sectFin w) htwo hb))
    (targetParameter_mem h27 D htwo w hb prime) (twoEll_pos D) m
  have hJ : J = Ideal.span {g} :=
    (imageGenerator_span D (D.V.sectFin w) prime htwo hb (originalLevel h27 D)).symm
  have hpow : J ^ m ≤ (Ideal.span {g}) ^ m :=
    le_of_eq (congrArg (fun I : Ideal (CompletedIntegers prime) => I ^ m) hJ)
  have hball := hpow herr
  change _ ∈ (((Ideal.span {g}) ^ m : Ideal (CompletedIntegers prime)) :
    Set (CompletedIntegers prime)) at hball
  rw [principal_pow_eq_ball] at hball
  have hbound : ‖(partialCorrection
      (integerPoint h27 D htwo w hw hb prime z tau htau j 0)
      (integerPoint h27 D htwo w hw hb prime z tau htau j 1)
      (originalIntegerMap D (D.V.sectFin w) prime (parameter D (D.V.sectFin w) htwo hb))
      (2 * D.ℓ) m - thetaCorrection J
      (integerPoint h27 D htwo w hw hb prime z tau htau j 0)
      (integerPoint h27 D htwo w hw hb prime z tau htau j 1)
      (originalIntegerMap D (D.V.sectFin w) prime (parameter D (D.V.sectFin w) htwo hb))
      (targetParameter_mem h27 D htwo w hb prime) (twoEll_pos D))‖ ≤ ‖g‖ ^ m := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hball
  rw [dist_eq_norm]
  exact hbound.trans_lt ((pow_le_pow_of_le_one (norm_nonneg g) hlt.le hm).trans_lt hn)

end Iut.SourceFaithful.GateANativeThetaOriginalCorrectionLimit
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalCorrectionLimit.evaluatedPartial
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalCorrectionLimit.evaluatedPartial_tendsto
