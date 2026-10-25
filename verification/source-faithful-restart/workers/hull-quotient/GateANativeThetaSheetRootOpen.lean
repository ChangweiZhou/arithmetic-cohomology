import GateANativeThetaSheetTauRatio
import Mathlib.RingTheory.Localization.Away.Basic

/-!
The actual principal open of the ORIGINAL doubled root chart
where its tautological root is invertible. The signed coordinate tau/xi is
constructed in this ring, without treating tau as a unit on a whole formal node.
For the hJoint application the root exponent is specialized to D.ell; its
subsequent all-N Kummer levels are separate. No finite TempObj/source E is inferred.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries
universe u
namespace Iut.SourceFaithful.GateANativeThetaSheetRootOpen
open NumberField Iut.LocalConstruct ActualNativeTateBase
open GateACuspRootAlgebra GateANativeThetaSheetDoubleRoot GateANativeThetaSheetTauRatio
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
  {N : ℕ} (hN : 0 < N) (i : ℤ)

/-- The actual original doubled node root ring. Its2N cusp coefficient and
Nth-root exponent remain distinct. -/
abbrev OriginalRootRing := DoubledRootAlg (Integers D w) (maximalIdeal D w)
  (parameter D w htwo hw) (parameter_mem D w htwo hw) hN i

/-- The literal tautological coordinate of that actual ring. -/
def xi : OriginalRootRing D w htwo hw hN i := AdjoinRoot.root _

/-- Actual principal open off the cusp-root divisor, rather than a fictitious
localization of a globally descended finite-level theta function. -/
abbrev RootOpen := Localization.Away (xi D w htwo hw hN i)

/-- The signed reciprocal normalized source coordinate tau/xi. -/
def signedCoordinate : RootOpen D w htwo hw hN i :=
  algebraMap (OriginalRootRing D w htwo hw hN i) (RootOpen D w htwo hw hN i)
    (AdjoinRoot.of _ (tauCoeff D w htwo hw i)) *
      IsLocalization.Away.invSelf (xi D w htwo hw hN i)

/-- The actual root polynomial gives the signed inverse-root equation on this
principal open. No analytic or source-class identification is assumed. -/
theorem signedCoordinate_power :
    signedCoordinate D w htwo hw hN i ^ N *
      algebraMap (OriginalRootRing D w htwo hw hN i) (RootOpen D w htwo hw hN i)
        (AdjoinRoot.of _ (doubledCoeff (Integers D w) (maximalIdeal D w)
          (parameter D w htwo hw) (parameter_mem D w htwo hw) hN i)) =
    (algebraMap (OriginalRootRing D w htwo hw hN i) (RootOpen D w htwo hw hN i)
      (AdjoinRoot.of _ (tauCoeff D w htwo hw i))) ^ N := by
  have hcalc {B S : Type u} [CommRing B] [CommRing S]
      (f : B →+* S) (x t c : B) (v : S)
      (hx : x ^ N = c) (hv : f x * v = 1) :
      (f t * v) ^ N * f c = (f t) ^ N := by
    have hc : f c = (f x) ^ N := (congrArg f hx).symm.trans (map_pow f x N)
    have hi : v ^ N * (f x) ^ N = 1 := by
      rw [← mul_pow, mul_comm v, hv, one_pow]
    rw [mul_pow, hc, mul_assoc, hi, mul_one]
  have hr : xi D w htwo hw hN i ^ N = AdjoinRoot.of _
      (doubledCoeff (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
        (parameter_mem D w htwo hw) hN i) := by
    exact root_pow (RingHom.id _) _ N
  exact hcalc (B := OriginalRootRing D w htwo hw hN i)
    (S := RootOpen D w htwo hw hN i)
    (algebraMap (OriginalRootRing D w htwo hw hN i) (RootOpen D w htwo hw hN i))
    (xi D w htwo hw hN i) (AdjoinRoot.of _ (tauCoeff D w htwo hw i))
    (AdjoinRoot.of _ (doubledCoeff (Integers D w) (maximalIdeal D w)
      (parameter D w htwo hw) (parameter_mem D w htwo hw) hN i))
    (IsLocalization.Away.invSelf (xi D w htwo hw hN i)) hr
    (IsLocalization.Away.mul_invSelf (S := RootOpen D w htwo hw hN i)
      (xi D w htwo hw hN i))

end Iut.SourceFaithful.GateANativeThetaSheetRootOpen
#print axioms Iut.SourceFaithful.GateANativeThetaSheetRootOpen.OriginalRootRing
#print axioms Iut.SourceFaithful.GateANativeThetaSheetRootOpen.xi
#print axioms Iut.SourceFaithful.GateANativeThetaSheetRootOpen.RootOpen
#print axioms Iut.SourceFaithful.GateANativeThetaSheetRootOpen.signedCoordinate
#print axioms Iut.SourceFaithful.GateANativeThetaSheetRootOpen.signedCoordinate_power
