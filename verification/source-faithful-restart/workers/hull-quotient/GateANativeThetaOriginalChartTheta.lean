import GateANativeThetaOriginalScalarSpecialization
import Iut.SourceFaithful.Algebra.ThetaLibraryBridge

/-! SOURCE ONLY. Literal source fixedell chart/half-period comparison. The
original r=qrootOf and marked z remain distinct; no delta=1 or model binding.
Automorphy retains every source monomial and sign. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalChartTheta
open NumberField Iut.LocalConstruct
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationPoints ActualOriginalThetaQEvaluationAnalytic
open GateANativeThetaOriginalMarkedCoordinate GateAOriginalScalarComparison
universe u
variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1)

include hb z in
/-- The SAME fixed source half-period, not the arbitrary marked z half-period. -/
theorem original_halfperiod_square :
    (qrootUnit D htwo (D.V.sectFin w) ^ D.ℓ) ^ 2 = (localTate h27 D w hw).t.q := by
  rw [← pow_mul, Nat.mul_comm D.ℓ 2]
  exact z.property.symm.trans (original_root_power h27 D htwo w hw hb z)

include htau in
/-- The original chart ell-th power is the original marked doubleUnit divided
by the fixed source half-period to the SAME chart label. -/
theorem original_chart_power (j : ℕ) :
    chartUnit D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau ^ D.ℓ =
      doubleUnit h27 D htwo w z tau j /
        (qrootUnit D htwo (D.V.sectFin w) ^ D.ℓ) ^ j := by
  rw [chartUnit_eq, div_pow]
  change fixedEllCoordinate h27 D htwo w z tau j ^ D.ℓ / _ = _
  rw [fixedEllCoordinate_ell h27 D htwo w z tau htau j]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm j D.ℓ]

include htau hb in
/-- Actual original raw theta at the literal source chart, with all half-period
monomials retained. This is an analytic equality, not a fibre-class comparison. -/
theorem original_chart_rawTheta (j : ℕ) :
    rawTheta h27 D w hw
      (chartUnit D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau ^ D.ℓ) =
      (-1 : K h27 D w) ^ (-(j : ℤ)) *
        ((qrootUnit D htwo (D.V.sectFin w) ^ D.ℓ : (K h27 D w)ˣ) : K h27 D w) ^
          (-((-(j : ℤ)) * (-(j : ℤ)))) *
        (doubleUnit h27 D htwo w z tau j : K h27 D w) ^ (-2 * (-(j : ℤ))) *
        rawTheta h27 D w hw (doubleUnit h27 D htwo w z tau j) := by
  rw [original_chart_power h27 D htwo w z tau htau j]
  have harg : doubleUnit h27 D htwo w z tau j /
      (qrootUnit D htwo (D.V.sectFin w) ^ D.ℓ) ^ j =
      (qrootUnit D htwo (D.V.sectFin w) ^ D.ℓ) ^ (-(j : ℤ)) *
        doubleUnit h27 D htwo w z tau j := by
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]
  rw [harg]
  exact Iut.SourceFaithful.Algebra.ThetaLibraryBridge.library_doubled_shift
    (localTate h27 D w hw).t (qrootUnit D htwo (D.V.sectFin w) ^ D.ℓ)
    (original_halfperiod_square h27 D htwo w hw hb z)
    (doubleUnit h27 D htwo w z tau j) (-(j : ℤ))

end Iut.SourceFaithful.GateANativeThetaOriginalChartTheta
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalChartTheta.original_halfperiod_square
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalChartTheta.original_chart_power
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalChartTheta.original_chart_rawTheta
