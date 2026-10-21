import LocalTemperedNativeCoverGenuine
import ActualOriginalThetaDivisionChartResidue

/-!
# Rational points of the ORIGINAL native normalization

The evaluation is constructed from the marked division-normalization chart
at the actual point P, then restricted along the literal original fixed-field
inclusion. There is no anonymous rational evaluation or decomposition section
input. This file does not assert a theta-germ identity.

Draft pending its own scoped check.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance low] Classical.propDecidable
universe u
open AffOrbicurve Pi1.Orbifold Iut.Anabelian.Genuine

namespace Iut.SourceFaithful.LocalTemperedNativeCoverPoint

open ActualOriginalThetaDivisionChartResidue

variable {k : Type u} [Field k] [CharZero k]
  (E : WeierstrassCurve k) [E.IsElliptic] (ell : ℕ)
  (M : AddSubgroup E.toAffine.Point)

/-- The literal inclusion of the native M-quotient normalization into the
original division normalization. -/
def nativeDivisionInclusion :
    (galoisData E ell M false).R →+* DivRing E ell :=
  (AffOrbicurve.ringMap (xG E) (geomField_le_QFieldX E ell M)).toRingHom

theorem nativeDivisionInclusion_base (a : k) :
    nativeDivisionInclusion E ell M
        (algebraMap k (galoisData E ell M false).R a) =
      algebraMap k (DivRing E ell) a := rfl

variable (P : E.toAffine.Point) (hP : effLevel ell • P ≠ 0)

/-- Construct the actual K-rational point of the SAME native normalization.
Both original division coordinates are marked at P before restriction. -/
def nativePointEvaluation : (galoisData E ell M false).R →ₐ[k] k := by
  let S := pointResidueOfPoint E ell P hP
  refine {
    toRingHom := (S.1.2.1.toRingHom.comp
      ((Ideal.Quotient.mk S.1.1).comp (nativeDivisionInclusion E ell M)))
    commutes' := ?_ }
  intro a
  change S.1.2.1 (Ideal.Quotient.mk S.1.1
    (nativeDivisionInclusion E ell M (algebraMap k (galoisData E ell M false).R a))) = a
  rw [nativeDivisionInclusion_base]
  exact S.1.2.2 a

/-- The constructed evaluation has its original completion constants pinned. -/
theorem nativePointEvaluation_base (a : k) :
    nativePointEvaluation E ell M P hP
        (algebraMap k (galoisData E ell M false).R a) = a :=
  (nativePointEvaluation E ell M P hP).commutes a

/-- This is the exact marked normalization residue restricted through the
original inclusion, not an independently selected rational point. -/
theorem nativePointEvaluation_restricts (a : (galoisData E ell M false).R) :
    nativePointEvaluation E ell M P hP a =
      (pointResidueOfPoint E ell P hP).1.2.1
        (Ideal.Quotient.mk (pointResidueOfPoint E ell P hP).1.1
          (nativeDivisionInclusion E ell M a)) := rfl

end Iut.SourceFaithful.LocalTemperedNativeCoverPoint

#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverPoint.nativeDivisionInclusion_base
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverPoint.nativePointEvaluation_base
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverPoint.nativePointEvaluation_restricts
