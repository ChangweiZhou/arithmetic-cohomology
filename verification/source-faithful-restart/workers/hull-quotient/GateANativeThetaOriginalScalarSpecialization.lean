import Iut.SourceFaithful.Algebra.OriginalScalarComparison
import GateANativeThetaOriginalMarkedCoordinate

/-!
Source-only direct substitution of the ORIGINAL r=qrootOf, arbitrary marked z
and original tau into the checked scalar kernel. The residual qOriginal^j is
retained. This does not assert that a scalar tauLaurent value is yet the actual
marked-fibre evaluation of canonical E; polynomial/node-map binding and global
source-sheet normalization remain separate required comparisons.
-/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalScalarSpecialization
open NumberField Iut.LocalConstruct
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationPoints ActualOriginalThetaQEvaluationAnalytic
open GateANativeThetaOriginalMarkedCoordinate GateAOriginalScalarComparison
universe u
variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1)
  (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))

/-- Literal original coefficient scalar, with fixed source root and original mark. -/
def originalTauScalar (j : ℕ) : (K h27 D w)ˣ :=
  tauAt D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau

/-- Kernel coordinate is exactly the saved original fixedell chart coordinate. -/
theorem originalChartUnit_val (j : ℕ) :
    (chartUnit D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau : K h27 D w) =
      fixedChartX h27 D htwo w z tau j := by
  rw [chartUnit_eq]
  simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val]
  rfl

include htau hb in
/-- Exact ORIGINAL scalar normalization, with the source monomial factor preserved. -/
theorem originalScalar_comparison (j : ℕ) :
    ((-1 : (K h27 D w)ˣ) ^ j) *
      (originalTauScalar h27 D htwo w z tau 0 / originalTauScalar h27 D htwo w z tau j) ^ D.ℓ =
        (localTate h27 D w hw).t.q ^ j *
          z.val ^ (-((D.ℓ : ℤ) * (j : ℤ) ^ 2)) := by
  have hz : z.val ^ (2 * D.ℓ) = qrootUnit D htwo (D.V.sectFin w) ^ (2 * D.ℓ) := z.property
  have hr : qrootUnit D htwo (D.V.sectFin w) ^ (2 * D.ℓ) =
      (localTate h27 D w hw).t.q :=
    hz.symm.trans (original_root_power h27 D htwo w hw hb z)
  simpa only [originalTauScalar, originalGaussian, hr] using
    original_scalar_comparison D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau
      (ell_odd h27 D) htau hz

include htau hb in
/-- Cross form uses the SAME original coefficient and preserves the same correction. -/
theorem originalScalar_comparison_cross (j : ℕ) :
    ((-1 : (K h27 D w)ˣ) ^ j) * (originalTauScalar h27 D htwo w z tau 0) ^ D.ℓ =
      (localTate h27 D w hw).t.q ^ j * z.val ^ (-((D.ℓ : ℤ) * (j : ℤ) ^ 2)) *
        (originalTauScalar h27 D htwo w z tau j) ^ D.ℓ := by
  have hz : z.val ^ (2 * D.ℓ) = qrootUnit D htwo (D.V.sectFin w) ^ (2 * D.ℓ) := z.property
  have hr : qrootUnit D htwo (D.V.sectFin w) ^ (2 * D.ℓ) =
      (localTate h27 D w hw).t.q :=
    hz.symm.trans (original_root_power h27 D htwo w hw hb z)
  simpa only [originalTauScalar, originalGaussian, hr] using
    original_scalar_comparison_cross D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau
      (ell_odd h27 D) htau hz

end Iut.SourceFaithful.GateANativeThetaOriginalScalarSpecialization
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalScalarSpecialization.originalTauScalar
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalScalarSpecialization.originalChartUnit_val
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalScalarSpecialization.originalScalar_comparison
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalScalarSpecialization.originalScalar_comparison_cross
