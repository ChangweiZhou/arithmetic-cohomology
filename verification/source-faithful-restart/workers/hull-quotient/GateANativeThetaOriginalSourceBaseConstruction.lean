import GateANativeThetaOriginalNodeEvaluation
import GateASourceConstTower
import FormalSchemes.BaseChange

/-! SOURCE ONLY. The actual fixed2ell source-constants node point is induced by
the original integer point, over actualTower.R(2ell)=O_K(2ell). This is not an
identification with the full doubled radical constants Jdouble_N. No independent
roots or presumed marked model. The node parameter here remains r=qrootOf; it
is not silently replaced by the separate division-model period r^ell.
The restriction square is in the importing OriginalSourceBaseChange module.
This constructor module remains UNVERIFIED until checked. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange
open NumberField Iut.LocalConstruct FormalSpectrum RestrictedLaurentSeries
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot ActualOriginalThetaQEvaluationPoints
open ActualNativeTateBase GateASourceConstTower.Actual GateANativeThetaSourceCoefficientMap
open GateANativeThetaOriginalNodeEvaluation GateANativeThetaOriginalMarkedCoordinate
open GateALevelNodeMap GateANativeThetaSourceIdeal
universe u
variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (prime : Nat.Primes) [Fact (residueChar (D.V.sectFin w) = prime)]
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1)

abbrev SourceRing := (actualTower D (D.V.sectFin w) htwo hb).R (originalLevel h27 D)
abbrev sourceIdeal : Ideal (SourceRing h27 D htwo w hb) :=
  (actualTower D (D.V.sectFin w) htwo hb).I (originalLevel h27 D)
abbrev sourceParameter : SourceRing h27 D htwo w hb :=
  (actualTower D (D.V.sectFin w) htwo hb).q (originalLevel h27 D)

/-- Reveal the EXISTING integral-closure algebra hidden by the actualTower projection. -/
local instance originalSourceAlgebra :
    Algebra (Integers D (D.V.sectFin w)) (SourceRing h27 D htwo w hb) :=
  (inferInstance : Algebra (Integers D (D.V.sectFin w))
    (SourceIntegers D (D.V.sectFin w) htwo hb (originalLevel h27 D)))

local instance sourceComplete :
    IsAdicComplete (sourceIdeal h27 D htwo w hb) (SourceRing h27 D htwo w hb) :=
  actualTower_isAdicComplete D (D.V.sectFin w) htwo hb (originalLevel h27 D)

/-- Actual original ideal maps into the radical ideal of the retained source constants. -/
theorem sourceOriginalIdeal_le :
    (maximalIdeal D (D.V.sectFin w)).map
      (algebraMap (Integers D (D.V.sectFin w)) (SourceRing h27 D htwo w hb)) ≤
        sourceIdeal h27 D htwo w hb :=
  Ideal.le_radical

/-- Concrete base-change morphism of the actual completed nodes, with power ONE. -/
def sourceNodeBaseChange :
    annulusAlgebra (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
      (parameter D (D.V.sectFin w) htwo hb) →+*
    annulusAlgebra (SourceRing h27 D htwo w hb) (sourceIdeal h27 D htwo w hb)
      (sourceParameter h27 D htwo w hb) :=
  nodeLevelMap (maximalIdeal D (D.V.sectFin w)) (sourceIdeal h27 D htwo w hb)
    (algebraMap (Integers D (D.V.sectFin w)) (SourceRing h27 D htwo w hb))
    (sourceOriginalIdeal_le h27 D htwo w hb)
    (parameter D (D.V.sectFin w) htwo hb) (sourceParameter h27 D htwo w hb) 1
    (by rw [pow_one]; exact (actualTower_q_twoEll D (D.V.sectFin w) htwo hb).symm)

/-- The source point is the literal base change of the constructed original integers. -/
def sourcePoint (j : ℕ) : Fin 2 → SourceRing h27 D htwo w hb :=
  fun i => algebraMap (Integers D (D.V.sectFin w)) (SourceRing h27 D htwo w hb)
    (integerSourcePoint h27 D htwo w hw hb z tau htau j i)

/-- Actual original polynomial completion evaluated in the complete SOURCE constants. -/
def originalToSourcePolyEval (j : ℕ) :
    RestrictedPowerSeries (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w)) 2 →+*
      SourceRing h27 D htwo w hb :=
  RestrictedPowerSeries.evalHom (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w)) 2
    (sourceIdeal h27 D htwo w hb) (sourceOriginalIdeal_le h27 D htwo w hb)
    (sourcePoint h27 D htwo w hw hb z tau htau j)

/-- Actual original source parameter compatibility at the prescribed2ell level. -/
theorem sourcePointXY (j : ℕ) :
    sourcePoint h27 D htwo w hw hb z tau htau j 0 *
      sourcePoint h27 D htwo w hw hb z tau htau j 1 = sourceParameter h27 D htwo w hb := by
  change algebraMap (Integers D (D.V.sectFin w)) (SourceRing h27 D htwo w hb)
      (fixedChartIntegerX h27 D htwo w z tau htau hw hb j) *
    algebraMap (Integers D (D.V.sectFin w)) (SourceRing h27 D htwo w hb)
      (fixedChartIntegerY h27 D htwo w z tau htau hw hb j) = _
  rw [← map_mul, fixedChartIntegerXY]
  exact (actualTower_q_twoEll D (D.V.sectFin w) htwo hb).symm

/-- Honest source integer evaluation, using its proved actual adic completeness. -/
def sourcePolyEval (j : ℕ) :
    RestrictedPowerSeries (SourceRing h27 D htwo w hb) (sourceIdeal h27 D htwo w hb) 2 →+*
      SourceRing h27 D htwo w hb :=
  RestrictedPowerSeries.evalHom (SourceRing h27 D htwo w hb) (sourceIdeal h27 D htwo w hb) 2
    (sourceIdeal h27 D htwo w hb)
    (by simpa only [Algebra.algebraMap_self, Ideal.map_id] using
      (le_rfl : sourceIdeal h27 D htwo w hb ≤ sourceIdeal h27 D htwo w hb))
    (sourcePoint h27 D htwo w hw hb z tau htau j)

/-- Exact source scalar square; the target is the same actual source integer ring. -/
theorem sourcePolyEval_base (j : ℕ) (a : SourceRing h27 D htwo w hb) :
    sourcePolyEval h27 D htwo w hw hb z tau htau j
      (algebraMap (SourceRing h27 D htwo w hb) _ a) = a := by
  rw [sourcePolyEval, AdicCompletion.algebraMap_apply, RestrictedPowerSeries.evalHom_of]
  exact (MvPolynomial.aeval (sourcePoint h27 D htwo w hw hb z tau htau j)).commutes a


/-- The exact annulus equation is derived, not supplied as an evaluation premise. -/
theorem sourcePolyEval_rel (j : ℕ) :
    sourcePolyEval h27 D htwo w hw hb z tau htau j
      (annulusRel (SourceRing h27 D htwo w hb) (sourceIdeal h27 D htwo w hb)
        (sourceParameter h27 D htwo w hb)) = 0 := by
  rw [annulusRel, map_sub, map_mul, sourcePolyEval_base]
  have hx : sourcePolyEval h27 D htwo w hw hb z tau htau j
      (annulusX (SourceRing h27 D htwo w hb) (sourceIdeal h27 D htwo w hb)) =
        sourcePoint h27 D htwo w hw hb z tau htau j 0 := by
    rw [sourcePolyEval, annulusX, RestrictedPowerSeries.evalHom_of, MvPolynomial.aeval_X]
  have hy : sourcePolyEval h27 D htwo w hw hb z tau htau j
      (annulusY (SourceRing h27 D htwo w hb) (sourceIdeal h27 D htwo w hb)) =
        sourcePoint h27 D htwo w hw hb z tau htau j 1 := by
    rw [sourcePolyEval, annulusY, RestrictedPowerSeries.evalHom_of, MvPolynomial.aeval_X]
  rw [hx, hy, sourcePointXY, sub_self]

/-- The constructed source node map; restriction to originalNodeEval still needs naturality. -/
def sourceNodeEval (j : ℕ) :
    annulusAlgebra (SourceRing h27 D htwo w hb) (sourceIdeal h27 D htwo w hb)
      (sourceParameter h27 D htwo w hb) →+* SourceRing h27 D htwo w hb :=
  Ideal.Quotient.lift _ (sourcePolyEval h27 D htwo w hw hb z tau htau j) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, sourcePolyEval_rel, zero_mul])

theorem sourceNodeEval_mk (j : ℕ)
    (p : RestrictedPowerSeries (SourceRing h27 D htwo w hb) (sourceIdeal h27 D htwo w hb) 2) :
    sourceNodeEval h27 D htwo w hw hb z tau htau j
      (annulusMk (SourceRing h27 D htwo w hb) (sourceIdeal h27 D htwo w hb)
        (sourceParameter h27 D htwo w hb) p) =
      sourcePolyEval h27 D htwo w hw hb z tau htau j p := by
  rfl


theorem sourceNodeEval_base (j : ℕ) (a : SourceRing h27 D htwo w hb) :
    sourceNodeEval h27 D htwo w hw hb z tau htau j
      (algebraMap (SourceRing h27 D htwo w hb) _ a) = a := by
  have hs : algebraMap (SourceRing h27 D htwo w hb) _ a =
      annulusMk (SourceRing h27 D htwo w hb) (sourceIdeal h27 D htwo w hb)
        (sourceParameter h27 D htwo w hb) (algebraMap (SourceRing h27 D htwo w hb) _ a) :=
    (AlgHom.commutes (annulusMk (SourceRing h27 D htwo w hb)
      (sourceIdeal h27 D htwo w hb) (sourceParameter h27 D htwo w hb)) a).symm
  rw [hs, sourceNodeEval_mk, sourcePolyEval_base]

/-- Filtration continuity of the CONSTRUCTED source node evaluation, without an extra premise. -/
theorem sourceNodeEval_ideal_le (j : ℕ) :
    (annulusIdealOfDefinition (SourceRing h27 D htwo w hb) (sourceIdeal h27 D htwo w hb)
      (sourceParameter h27 D htwo w hb)).map
        (sourceNodeEval h27 D htwo w hw hb z tau htau j) ≤ sourceIdeal h27 D htwo w hb := by
  rw [← annulus_map_eq, Ideal.map_map]
  have hs : (sourceNodeEval h27 D htwo w hw hb z tau htau j).comp
      (algebraMap (SourceRing h27 D htwo w hb) _) = RingHom.id _ :=
    RingHom.ext (sourceNodeEval_base h27 D htwo w hw hb z tau htau j)
  rw [hs, Ideal.map_id]

theorem sourceNodeEval_X (j : ℕ) :
    sourceNodeEval h27 D htwo w hw hb z tau htau j
      (overlapX (SourceRing h27 D htwo w hb) (sourceIdeal h27 D htwo w hb)
        (sourceParameter h27 D htwo w hb)) = sourcePoint h27 D htwo w hw hb z tau htau j 0 := by
  rw [overlapX, sourceNodeEval_mk, sourcePolyEval, annulusX,
    RestrictedPowerSeries.evalHom_of, MvPolynomial.aeval_X]

theorem sourceNodeEval_Y (j : ℕ) :
    sourceNodeEval h27 D htwo w hw hb z tau htau j
      (overlapY (SourceRing h27 D htwo w hb) (sourceIdeal h27 D htwo w hb)
        (sourceParameter h27 D htwo w hb)) = sourcePoint h27 D htwo w hw hb z tau htau j 1 := by
  rw [overlapY, sourceNodeEval_mk, sourcePolyEval, annulusY,
    RestrictedPowerSeries.evalHom_of, MvPolynomial.aeval_X]

/-- Same retained coefficient map applied after the actual source integer point. -/
def sourceCompletedNodeEval (j : ℕ) :
    annulusAlgebra (SourceRing h27 D htwo w hb) (sourceIdeal h27 D htwo w hb)
      (sourceParameter h27 D htwo w hb) →+* GateANativeThetaCompletedIntegers.CompletedIntegers prime :=
  (coefficientMap D (D.V.sectFin w) prime htwo hb (originalLevel h27 D)).comp
    (sourceNodeEval h27 D htwo w hw hb z tau htau j)


end Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange.sourcePoint
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange.sourcePointXY
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange.sourcePolyEval
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange.sourcePolyEval_rel
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange.sourceNodeEval
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange.sourceCompletedNodeEval
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange.sourceOriginalIdeal_le
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange.sourceNodeBaseChange
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange.sourceNodeEval_mk
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange.sourcePolyEval_base
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange.sourceNodeEval_base
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange.sourceNodeEval_ideal_le
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange.sourceNodeEval_X
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange.sourceNodeEval_Y
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalSourceBaseChange.originalToSourcePolyEval
