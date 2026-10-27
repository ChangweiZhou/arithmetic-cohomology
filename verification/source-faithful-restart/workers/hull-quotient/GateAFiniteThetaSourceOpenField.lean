import GateAFiniteThetaOriginalCoordinateAssembly
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! SOURCE ONLY. Canonical embedding of the EXACT Psi pullback into the SAME
fraction field, with its derived fraction-ring instance. No supplied source embedding. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaSourceOpenField
open WeierstrassCurve GateAFiniteThetaNativeSourceOpen
variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [IsDomain R] [Algebra k R]
  (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)

def punctureFieldMap (g : E.toAffine.CoordinateRing →ₐ[k] R)
    (hq : g (ActualOriginalThetaDivisionChartIso.sElem E n) ≠ 0) :
    SourcePuncturedRing E n g →ₐ[k] FractionRing R :=
  IsLocalization.Away.liftAlgHom _
    (f := IsScalarTower.toAlgHom k R (FractionRing R))
    (isUnit_iff_ne_zero.mpr (fun h => hq ((IsFractionRing.injective R (FractionRing R))
      (h.trans (map_zero (algebraMap R (FractionRing R))).symm))))

theorem punctureFieldMap_value (g : E.toAffine.CoordinateRing →ₐ[k] R)
    (hq : g (ActualOriginalThetaDivisionChartIso.sElem E n) ≠ 0) (a : R) :
    punctureFieldMap E n g hq (algebraMap R (SourcePuncturedRing E n g) a) =
      algebraMap R (FractionRing R) a := by
  change IsLocalization.Away.lift _ _ (algebraMap R (SourcePuncturedRing E n g) a) = _
  rw [IsLocalization.Away.lift_eq]
  rfl

theorem punctureFieldMap_fractionRing (g : E.toAffine.CoordinateRing →ₐ[k] R)
    (hq : g (ActualOriginalThetaDivisionChartIso.sElem E n) ≠ 0) :
    letI := (punctureFieldMap E n g hq).toRingHom.toAlgebra
    IsFractionRing (SourcePuncturedRing E n g) (FractionRing R) := by
  letI := (punctureFieldMap E n g hq).toRingHom.toAlgebra
  letI : IsScalarTower R (SourcePuncturedRing E n g) (FractionRing R) :=
    IsScalarTower.of_algebraMap_eq fun a => (punctureFieldMap_value E n g hq a).symm
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers (g (ActualOriginalThetaDivisionChartIso.sElem E n)))
    (SourcePuncturedRing E n g) (FractionRing R)

theorem punctureFieldMap_injective (g : E.toAffine.CoordinateRing →ₐ[k] R)
    (hq : g (ActualOriginalThetaDivisionChartIso.sElem E n) ≠ 0) :
    Function.Injective (punctureFieldMap E n g hq) := by
  letI := (punctureFieldMap E n g hq).toRingHom.toAlgebra
  letI := punctureFieldMap_fractionRing E n g hq
  exact IsFractionRing.injective (SourcePuncturedRing E n g) (FractionRing R)

end Iut.SourceFaithful.GateAFiniteThetaSourceOpenField
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceOpenField.punctureFieldMap
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceOpenField.punctureFieldMap_value
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceOpenField.punctureFieldMap_fractionRing
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceOpenField.punctureFieldMap_injective
