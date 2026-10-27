import GateAFiniteThetaOriginalPowerMap
import GateAFiniteThetaSourcePower

/-! SOURCE ONLY. Derived lattice-refined Tate parameter for the Q-coordinate
u², distinct from auxiliary u^(2ell) base projection. This constructs the
literal marked-component coordinate map only; all other geometric components,
source formal-chain comparison and Galois descent are NOT deleted or inferred. -/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaDivisionSourceLift
open NumberField Iut.LocalConstruct TateCurvesTheta
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationPoints GateANativeThetaOriginalMarkedCoordinate
open GateAFiniteThetaOriginalSourceParameter GateAFiniteThetaOriginalPowerMap
open GateAFiniteThetaSourcePunctures GateAFiniteThetaSourcePower
open GateAFiniteThetaCoordinateEvaluation GateAFiniteThetaActualPowerFractions
variable (h27 : AffOrbicurve.CanLift27.{0})
  (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)

/-- qS'=c^ell uses the SAME retained c; it is not silently z^ell. -/
def divisionSourceParameter : TateParameter (K h27 D w) :=
  halfParameter (sourceParameter h27 D htwo w hb) D.ℓ D.prime.ℓ_prime.pos

include z in
/-- Squaring on this refined parameter reaches the ORIGINAL Tate curve. -/
theorem divisionSourceParameter_square :
    (divisionSourceParameter h27 D htwo w hb).q^2 = (localTate h27 D w hw).t.q := by
  change ((sourceParameter h27 D htwo w hb).q^D.ℓ)^2 = _
  rw [← pow_mul,Nat.mul_comm D.ℓ 2]
  exact sourceParameter_power h27 D htwo w hw hb z

include hb z tau htau in
/-- The SAME v_j is cusp-free under u² as required for the division coordinate.
This is derived from its already checked cusp-free original base projection. -/
theorem originalMarked_not_divisionCusp (j : ℕ) :
    ¬ sourceCusp (localTate h27 D w hw).t 1
      (fixedEllCoordinate h27 D htwo w z tau j) := by
  rintro ⟨k,hk⟩
  have hn := originalMarked_not_cusp h27 D htwo w hw hb z tau htau j
  apply hn
  refine ⟨k*(D.ℓ : ℤ),?_⟩
  have hk' : ((fixedEllCoordinate h27 D htwo w z tau j : (K h27 D w)ˣ) : K h27 D w)^2 =
      (((localTate h27 D w hw).t.q : (K h27 D w)ˣ) : K h27 D w)^k := by
    simpa only [Nat.mul_one] using hk
  rw [pow_mul,hk',← zpow_natCast,← zpow_mul]

/-- Literal original Q-coordinate representative, on the refined parameter. -/
def divisionWitness (j : ℕ) : OffOrbit (divisionSourceParameter h27 D htwo w hb) :=
  ⟨fixedEllCoordinate h27 D htwo w z tau j,
    source_offOrbit (localTate h27 D w hw).t (divisionSourceParameter h27 D htwo w hb) 1
      (by simpa only [Nat.mul_one] using divisionSourceParameter_square h27 D htwo w hw hb z) _
      (originalMarked_not_divisionCusp h27 D htwo w hw hb z tau htau j)⟩

include z tau htau in
/-- Correct squared-representative coordinate algebra; no native field
embedding/nonconstancy/source-model comparison is postulated by this map. -/
theorem exists_divisionCoordinatePowerMap (j : ℕ) :
    ∃ A B d : WeierstrassCurve.Affine.CoordinateRing
        (Curve (divisionSourceParameter h27 D htwo w hb)), d ≠ 0 ∧
      ∃ g : WeierstrassCurve.Affine.CoordinateRing (Curve (localTate h27 D w hw).t) →ₐ[K h27 D w]
        Localization.Away d,
        g (GateAKernels.TateFraction.xGen (localTate h27 D w hw).t.tateCurve) =
          GateAKernels.TateFraction.xFrac (divisionSourceParameter h27 D htwo w hb).tateCurve A d ∧
        g (GateAKernels.TateFraction.yGen (localTate h27 D w hw).t.tateCurve) =
          GateAKernels.TateFraction.yFrac (divisionSourceParameter h27 D htwo w hb).tateCurve B d := by
  exact exists_actualPowerAlgebraMap (localTate h27 D w hw).t
    (divisionSourceParameter h27 D htwo w hb) 1 (by decide)
    (by simpa only [Nat.mul_one] using divisionSourceParameter_square h27 D htwo w hw hb z)
    (by norm_num) (divisionWitness h27 D htwo w hw hb z tau htau j)
    (power_offOrbit (localTate h27 D w hw).t 1 _
      (originalMarked_not_divisionCusp h27 D htwo w hw hb z tau htau j))

end Iut.SourceFaithful.GateAFiniteThetaDivisionSourceLift
#print axioms Iut.SourceFaithful.GateAFiniteThetaDivisionSourceLift.divisionSourceParameter_square
#print axioms Iut.SourceFaithful.GateAFiniteThetaDivisionSourceLift.originalMarked_not_divisionCusp
#print axioms Iut.SourceFaithful.GateAFiniteThetaDivisionSourceLift.exists_divisionCoordinatePowerMap
