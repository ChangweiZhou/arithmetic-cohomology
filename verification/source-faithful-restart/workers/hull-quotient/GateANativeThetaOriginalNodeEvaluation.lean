import GateANativeThetaOriginalMarkedCoordinate
import GateANativeThetaSourceIdeal
import FormalSchemes.TateTransition

/-!
Source-only draft. Actual evaluation of the ORIGINAL fixed2ell node at the
constructed original marked integer coordinates. The target ideal is the exact
source image ideal, with its derived K4 adic completeness. No evaluation hom,
boundedness, theta value, source-model comparison or equivariance is assumed.
This constructs a node point, not its still-required marked TempObj association.
-/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalNodeEvaluation
open NumberField Iut.LocalConstruct FormalSpectrum RestrictedLaurentSeries
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationPoints
open ActualNativeTateBase GateASourceConstTower.Actual GateASourceConstants
open GateANativeThetaCompletedIntegers GateANativeThetaSourceIntegerMap
open GateANativeThetaSourceCoefficientMap GateANativeThetaSourceIdeal
open GateANativeThetaOriginalMarkedCoordinate
universe u
variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (prime : Nat.Primes) [Fact (residueChar (D.V.sectFin w) = prime)]
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1)

/-- Exact source level of the fixed original parameter. -/
def originalLevel : ℕ+ := ⟨2 * D.ℓ, twoEll_pos D⟩

/-- The original ideal maps into the actual source image ideal used for evaluation. -/
theorem originalIdeal_image_le (N : ℕ+) :
    (maximalIdeal D (D.V.sectFin w)).map (originalIntegerMap D (D.V.sectFin w) prime) ≤
      imageIdeal D (D.V.sectFin w) prime htwo hb N := by
  have hs : (coefficientMap D (D.V.sectFin w) prime htwo hb N).comp
      (algebraMap (Integers D (D.V.sectFin w))
        (SourceIntegers D (D.V.sectFin w) htwo hb N)) =
        originalIntegerMap D (D.V.sectFin w) prime :=
    RingHom.ext (coefficientMap_base D (D.V.sectFin w) prime htwo hb N)
  unfold imageIdeal radIdeal
  have hm := Ideal.map_map (I := maximalIdeal D (D.V.sectFin w))
    (algebraMap (Integers D (D.V.sectFin w)) (SourceIntegers D (D.V.sectFin w) htwo hb N))
    (coefficientMap D (D.V.sectFin w) prime htwo hb N)
  have he := congrArg (fun f : Integers D (D.V.sectFin w) →+* CompletedIntegers prime =>
    (maximalIdeal D (D.V.sectFin w)).map f) hs
  exact (le_of_eq (hm.trans he).symm).trans (Ideal.map_mono Ideal.le_radical)

/-- Coordinates first lie in the genuine ORIGINAL integer ring. -/
def integerSourcePoint (j : ℕ) : Fin 2 → Integers D (D.V.sectFin w) :=
  ![fixedChartIntegerX h27 D htwo w z tau htau hw hb j,
    fixedChartIntegerY h27 D htwo w z tau htau hw hb j]

/-- Evaluation coordinates are images of actual constructed ORIGINAL integers. -/
def integerPoint (j : ℕ) : Fin 2 → CompletedIntegers prime :=
  ![originalIntegerMap D (D.V.sectFin w) prime
      (fixedChartIntegerX h27 D htwo w z tau htau hw hb j),
    originalIntegerMap D (D.V.sectFin w) prime
      (fixedChartIntegerY h27 D htwo w z tau htau hw hb j)]

/-- Original integer-valued polynomial completion, using its genuine adic completeness. -/
def nodeSourcePolyEval (j : ℕ) :
    RestrictedPowerSeries (Integers D (D.V.sectFin w))
      (maximalIdeal D (D.V.sectFin w)) 2 →+* Integers D (D.V.sectFin w) :=
  RestrictedPowerSeries.evalHom (Integers D (D.V.sectFin w))
    (maximalIdeal D (D.V.sectFin w)) 2 (maximalIdeal D (D.V.sectFin w))
    (by simpa only [Algebra.algebraMap_self, Ideal.map_id] using
      (le_rfl : maximalIdeal D (D.V.sectFin w) ≤ maximalIdeal D (D.V.sectFin w)))
    (integerSourcePoint h27 D htwo w hw hb z tau htau j)

/-- Compose the actual original integer evaluation with the SAME retained map.
This avoids the vendor evalHom same-universe restriction without changing fields. -/
def nodePolyEval (j : ℕ) :
    RestrictedPowerSeries (Integers D (D.V.sectFin w))
      (maximalIdeal D (D.V.sectFin w)) 2 →+* CompletedIntegers prime :=
  (originalIntegerMap D (D.V.sectFin w) prime).comp
    (nodeSourcePolyEval h27 D htwo w hw hb z tau htau j)

theorem nodePolyEval_X (j : ℕ) :
    nodePolyEval h27 D htwo w hw hb prime z tau htau j
      (annulusX (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))) =
        integerPoint h27 D htwo w hw hb prime z tau htau j 0 := by
  rw [nodePolyEval, RingHom.comp_apply, nodeSourcePolyEval, annulusX,
    RestrictedPowerSeries.evalHom_of, MvPolynomial.aeval_X]
  rfl

theorem nodePolyEval_Y (j : ℕ) :
    nodePolyEval h27 D htwo w hw hb prime z tau htau j
      (annulusY (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))) =
        integerPoint h27 D htwo w hw hb prime z tau htau j 1 := by
  rw [nodePolyEval, RingHom.comp_apply, nodeSourcePolyEval, annulusY,
    RestrictedPowerSeries.evalHom_of, MvPolynomial.aeval_X]
  rfl

theorem nodePolyEval_base (j : ℕ) (a : Integers D (D.V.sectFin w)) :
    nodePolyEval h27 D htwo w hw hb prime z tau htau j
      (algebraMap (Integers D (D.V.sectFin w)) _ a) =
        originalIntegerMap D (D.V.sectFin w) prime a := by
  rw [nodePolyEval, RingHom.comp_apply, nodeSourcePolyEval, AdicCompletion.algebraMap_apply,
    RestrictedPowerSeries.evalHom_of]
  exact congrArg (originalIntegerMap D (D.V.sectFin w) prime)
    ((MvPolynomial.aeval (integerSourcePoint h27 D htwo w hw hb z tau htau j)).commutes a)

theorem nodePolyEval_rel (j : ℕ) :
    nodePolyEval h27 D htwo w hw hb prime z tau htau j
      (annulusRel (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb)) = 0 := by
  rw [annulusRel, map_sub, map_mul, nodePolyEval_X, nodePolyEval_Y, nodePolyEval_base]
  change originalIntegerMap D (D.V.sectFin w) prime
      (fixedChartIntegerX h27 D htwo w z tau htau hw hb j) *
    originalIntegerMap D (D.V.sectFin w) prime
      (fixedChartIntegerY h27 D htwo w z tau htau hw hb j) - _ = 0
  rw [← map_mul, fixedChartIntegerXY]
  exact sub_self _

/-- The constructed map from the actual ORIGINAL completed annulus quotient. -/
def originalNodeEval (j : ℕ) :
    annulusAlgebra (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
      (parameter D (D.V.sectFin w) htwo hb) →+* CompletedIntegers prime :=
  Ideal.Quotient.lift _ (nodePolyEval h27 D htwo w hw hb prime z tau htau j) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, nodePolyEval_rel, zero_mul])

theorem originalNodeEval_mk (j : ℕ)
    (p : RestrictedPowerSeries (Integers D (D.V.sectFin w))
      (maximalIdeal D (D.V.sectFin w)) 2) :
    originalNodeEval h27 D htwo w hw hb prime z tau htau j
      (annulusMk (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb) p) =
      nodePolyEval h27 D htwo w hw hb prime z tau htau j p := by
  rfl

theorem originalNodeEval_base (j : ℕ) (a : Integers D (D.V.sectFin w)) :
    originalNodeEval h27 D htwo w hw hb prime z tau htau j
      (algebraMap (Integers D (D.V.sectFin w)) _ a) =
        originalIntegerMap D (D.V.sectFin w) prime a := by
  have hs : algebraMap (Integers D (D.V.sectFin w)) _ a =
      annulusMk (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb) (algebraMap (Integers D (D.V.sectFin w)) _ a) :=
    (AlgHom.commutes (annulusMk (Integers D (D.V.sectFin w))
      (maximalIdeal D (D.V.sectFin w)) (parameter D (D.V.sectFin w) htwo hb)) a).symm
  rw [hs, originalNodeEval_mk, nodePolyEval_base]

/-- Exact ideal transport needed by the checked correction-limit naturality theorem. -/
theorem originalNodeEval_ideal_le (j : ℕ) :
    (annulusIdealOfDefinition (Integers D (D.V.sectFin w))
      (maximalIdeal D (D.V.sectFin w)) (parameter D (D.V.sectFin w) htwo hb)).map
        (originalNodeEval h27 D htwo w hw hb prime z tau htau j) ≤
      imageIdeal D (D.V.sectFin w) prime htwo hb (originalLevel h27 D) := by
  rw [← annulus_map_eq, Ideal.map_map]
  have hs : (originalNodeEval h27 D htwo w hw hb prime z tau htau j).comp
      (algebraMap (Integers D (D.V.sectFin w)) _) =
      originalIntegerMap D (D.V.sectFin w) prime :=
    RingHom.ext (originalNodeEval_base h27 D htwo w hw hb prime z tau htau j)
  rw [hs]
  exact originalIdeal_image_le h27 D htwo w hb prime (originalLevel h27 D)

theorem originalNodeEval_X (j : ℕ) :
    originalNodeEval h27 D htwo w hw hb prime z tau htau j
      (overlapX (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb)) =
      integerPoint h27 D htwo w hw hb prime z tau htau j 0 := by
  rw [overlapX, originalNodeEval_mk, nodePolyEval_X]

theorem originalNodeEval_Y (j : ℕ) :
    originalNodeEval h27 D htwo w hw hb prime z tau htau j
      (overlapY (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb)) =
      integerPoint h27 D htwo w hw hb prime z tau htau j 1 := by
  rw [overlapY, originalNodeEval_mk, nodePolyEval_Y]

end Iut.SourceFaithful.GateANativeThetaOriginalNodeEvaluation
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalNodeEvaluation.originalLevel
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalNodeEvaluation.originalIdeal_image_le
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalNodeEvaluation.integerPoint
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalNodeEvaluation.nodePolyEval
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalNodeEvaluation.nodePolyEval_X
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalNodeEvaluation.nodePolyEval_Y
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalNodeEvaluation.nodePolyEval_base
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalNodeEvaluation.nodePolyEval_rel
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalNodeEvaluation.originalNodeEval
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalNodeEvaluation.originalNodeEval_mk
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalNodeEvaluation.originalNodeEval_base
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalNodeEvaluation.originalNodeEval_ideal_le
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalNodeEvaluation.originalNodeEval_X
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalNodeEvaluation.originalNodeEval_Y
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalNodeEvaluation.integerSourcePoint
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalNodeEvaluation.nodeSourcePolyEval
