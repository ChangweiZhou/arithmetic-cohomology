import GateANativeThetaSheetOpenMaps

/-!
UNVERIFIED immediate global-section bridge on the SAME actual doubled root
charts. The backward principal-open lift is constructed from the actual root
relation, and the original vertical tau/xi coordinates agree across overlaps.
No smaller base open, new source field, TempObj or source eta is assumed.
The generic-fibre unit assertion and full chain gluing remain separate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries
universe u
namespace Iut.SourceFaithful.GateAThetaObjectSignedSection
open NumberField Iut.LocalConstruct ActualNativeTateBase
open GateACuspRootAlgebra GateANativeThetaSheetDoubleRoot
open GateANativeThetaSheetRootOpen GateANativeThetaSheetOpenMaps GateANativeThetaSheetTauRatio
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
  {N : ℕ} (hN : 0 < N) (i : ℤ)

/-- The actual backward map into the same localized overlap root ring. -/
def backwardSource : OriginalRootRing D w htwo hw hN (i+1) →+*
    OverlapOpen D w htwo hw hN i :=
  (algebraMap (OverlapRootRing D w htwo hw hN i) (OverlapOpen D w htwo hw hN i)).comp
    (doubledBackward (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
      (parameter_mem D w htwo hw) hN i)

/-- Backward root invertibility follows from the original T²-root transition,
not an independent unit hypothesis. -/
lemma backwardSource_xi_isUnit :
    IsUnit (backwardSource D w htwo hw hN i (xi D w htwo hw hN (i+1))) := by
  have h := congrArg
    (algebraMap (OverlapRootRing D w htwo hw hN i) (OverlapOpen D w htwo hw hN i))
    (doubled_root_relation (Integers D w) (maximalIdeal D w)
      (parameter D w htwo hw) (parameter_mem D w htwo hw) hN i)
  rw [map_mul] at h
  have hf : IsUnit (forwardSource D w htwo hw hN i (xi D w htwo hw hN i)) := by
    rw [forwardSource_xi]
    exact IsLocalization.Away.algebraMap_isUnit (overlapXi D w htwo hw hN i)
  change IsUnit ((algebraMap (OverlapRootRing D w htwo hw hN i)
    (OverlapOpen D w htwo hw hN i))
      (doubledBackward (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
        (parameter_mem D w htwo hw) hN i (AdjoinRoot.root _)))
  apply isUnit_of_mul_isUnit_right
  rw [← h]
  exact hf

/-- The actual backward principal-open lift; its only unit proof is derived above. -/
def backwardOpen : RootOpen D w htwo hw hN (i+1) →+* OverlapOpen D w htwo hw hN i :=
  IsLocalization.Away.lift (g := backwardSource D w htwo hw hN i)
    (xi D w htwo hw hN (i+1)) (backwardSource_xi_isUnit D w htwo hw hN i)

lemma backwardOpen_base (a : OriginalRootRing D w htwo hw hN (i+1)) :
    backwardOpen D w htwo hw hN i
      (algebraMap (OriginalRootRing D w htwo hw hN (i+1))
        (RootOpen D w htwo hw hN (i+1)) a) =
    backwardSource D w htwo hw hN i a :=
  IsLocalization.Away.lift_eq _ _ _

/-- The concrete signed coordinate times the inverted original root is tau. -/
lemma signedCoordinate_mul_xi (j : ℤ) :
    signedCoordinate D w htwo hw hN j *
      algebraMap (OriginalRootRing D w htwo hw hN j) (RootOpen D w htwo hw hN j)
        (xi D w htwo hw hN j) =
    algebraMap (OriginalRootRing D w htwo hw hN j) (RootOpen D w htwo hw hN j)
      (AdjoinRoot.of _ (tauCoeff D w htwo hw j)) := by
  unfold signedCoordinate
  rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf (xi D w htwo hw hN j)),
    IsLocalization.Away.mul_invSelf, mul_one]

/-- The original normalized coordinates glue across the actual doubled overlap.
The same T² transition is cancelled only after the actual root is inverted. -/
lemma signedCoordinate_adjacent :
    forwardOpen D w htwo hw hN i (signedCoordinate D w htwo hw hN i) =
      backwardOpen D w htwo hw hN i (signedCoordinate D w htwo hw hN (i+1)) := by
  let f := forwardOpen D w htwo hw hN i
  let b := backwardOpen D w htwo hw hN i
  let xf := forwardSource D w htwo hw hN i (xi D w htwo hw hN i)
  let xb := backwardSource D w htwo hw hN i (xi D w htwo hw hN (i+1))
  let tf := forwardSource D w htwo hw hN i (AdjoinRoot.of _ (tauCoeff D w htwo hw i))
  let tb := backwardSource D w htwo hw hN i (AdjoinRoot.of _ (tauCoeff D w htwo hw (i+1)))
  have hxf : IsUnit xf := by
    dsimp [xf]
    rw [forwardSource_xi]
    exact IsLocalization.Away.algebraMap_isUnit (overlapXi D w htwo hw hN i)
  have hxb : IsUnit xb := backwardSource_xi_isUnit D w htwo hw hN i
  have hf : f (signedCoordinate D w htwo hw hN i) * xf = tf := by
    have h := congrArg f (signedCoordinate_mul_xi D w htwo hw hN i)
    rw [map_mul, forwardOpen_base, forwardOpen_base] at h
    exact h
  have hb : b (signedCoordinate D w htwo hw hN (i+1)) * xb = tb := by
    have h := congrArg b (signedCoordinate_mul_xi D w htwo hw hN (i+1))
    rw [map_mul, backwardOpen_base, backwardOpen_base] at h
    exact h
  have hcross : tf * xb = tb * xf := by
    have h := congrArg
      (algebraMap (OverlapRootRing D w htwo hw hN i) (OverlapOpen D w htwo hw hN i))
      (signed_reciprocal_cross D w htwo hw hN i)
    simp only [map_mul] at h
    simpa only [tf, tb, xf, xb, forwardSource, backwardSource, RingHom.comp_apply,
      doubledForward, doubledBackward, forwardRoot_of, backwardRoot_of,
      mul_comm] using h.symm
  apply (hxf.mul hxb).mul_right_cancel
  calc
    f (signedCoordinate D w htwo hw hN i) * (xf*xb) = tf*xb := by rw [← mul_assoc, hf]
    _ = tb*xf := hcross
    _ = b (signedCoordinate D w htwo hw hN (i+1)) * (xf*xb) := by
      rw [← hb]
      ring

end Iut.SourceFaithful.GateAThetaObjectSignedSection
#print axioms Iut.SourceFaithful.GateAThetaObjectSignedSection.backwardOpen
#print axioms Iut.SourceFaithful.GateAThetaObjectSignedSection.signedCoordinate_adjacent
