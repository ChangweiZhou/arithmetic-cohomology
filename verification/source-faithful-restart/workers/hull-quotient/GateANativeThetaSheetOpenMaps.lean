import GateANativeThetaSheetRootOpen

/-!
UNVERIFIED DRAFT. Canonical maps on the actual principal root opens. Every
root image/invertibility assertion is derived from the concrete doubled chart
morphisms. No marked residue map, source action or equivariance is an input.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries
universe u
namespace Iut.SourceFaithful.GateANativeThetaSheetOpenMaps
open NumberField Iut.LocalConstruct ActualNativeTateBase
open GateACuspRootAlgebra GateANativeThetaSheetDoubleRoot GateANativeThetaSheetRootOpen
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
  {N : ℕ} (hN : 0 < N) (i : ℤ)

abbrev OverlapRootRing := RootAlg
  (overlapQuotHom (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
    (IsNoetherian.noetherian _)
    (doubledCoeff (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
      (parameter_mem D w htwo hw) hN i)) N

def overlapXi : OverlapRootRing D w htwo hw hN i := AdjoinRoot.root _

abbrev OverlapOpen := Localization.Away (overlapXi D w htwo hw hN i)

/-- Actual doubled forward restriction followed by the actual principal-open map. -/
def forwardSource : OriginalRootRing D w htwo hw hN i →+* OverlapOpen D w htwo hw hN i :=
  (algebraMap (OverlapRootRing D w htwo hw hN i) (OverlapOpen D w htwo hw hN i)).comp
    (doubledForward (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
      (parameter_mem D w htwo hw) hN i)

theorem forwardSource_xi :
    forwardSource D w htwo hw hN i (xi D w htwo hw hN i) =
      algebraMap (OverlapRootRing D w htwo hw hN i) (OverlapOpen D w htwo hw hN i)
        (overlapXi D w htwo hw hN i) := by
  unfold forwardSource
  rw [RingHom.comp_apply]
  apply congrArg (algebraMap (OverlapRootRing D w htwo hw hN i)
    (OverlapOpen D w htwo hw hN i))
  unfold doubledForward xi overlapXi
  exact forwardRoot_root

/-- The principal-open lift exists because the ORIGINAL forward root image
is the actual overlap root, which has just been inverted. -/
def forwardOpen : RootOpen D w htwo hw hN i →+* OverlapOpen D w htwo hw hN i :=
  IsLocalization.Away.lift (g := forwardSource D w htwo hw hN i)
    (xi D w htwo hw hN i) (by
      rw [forwardSource_xi]
      exact IsLocalization.Away.algebraMap_isUnit (overlapXi D w htwo hw hN i))

theorem forwardOpen_base (a : OriginalRootRing D w htwo hw hN i) :
    forwardOpen D w htwo hw hN i
        (algebraMap (OriginalRootRing D w htwo hw hN i) (RootOpen D w htwo hw hN i) a) =
      forwardSource D w htwo hw hN i a := by
  exact IsLocalization.Away.lift_eq _ _ _

end Iut.SourceFaithful.GateANativeThetaSheetOpenMaps
#print axioms Iut.SourceFaithful.GateANativeThetaSheetOpenMaps.OverlapRootRing
#print axioms Iut.SourceFaithful.GateANativeThetaSheetOpenMaps.overlapXi
#print axioms Iut.SourceFaithful.GateANativeThetaSheetOpenMaps.OverlapOpen
#print axioms Iut.SourceFaithful.GateANativeThetaSheetOpenMaps.forwardSource
#print axioms Iut.SourceFaithful.GateANativeThetaSheetOpenMaps.forwardSource_xi
#print axioms Iut.SourceFaithful.GateANativeThetaSheetOpenMaps.forwardOpen
#print axioms Iut.SourceFaithful.GateANativeThetaSheetOpenMaps.forwardOpen_base
