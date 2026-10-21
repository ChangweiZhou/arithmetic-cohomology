import LocalTemperedNativeCoverDoubleResidue
import LocalTemperedNativeCoverTempered

/-!+# The marked rational point restricts through the original quotient cover

The division-normalization comparison is restricted along the SAME native
fixed-field inclusions. The resulting map is the original native scalar
map, with no rational-point compatibility premise.

Draft pending scoped verification.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance low] Classical.propDecidable
universe u
open WeierstrassCurve AffOrbicurve Pi1.Orbifold Iut.Anabelian Iut.Anabelian.Genuine

namespace Iut.SourceFaithful.LocalTemperedNativeCoverPointRestriction

open ActualOriginalThetaDivisionChartResidue LocalTemperedNativeCoverPoint
open LocalTemperedNativeCoverDivisionMap LocalTemperedNativeCoverDoubleResidue
open LocalTemperedNativeCoverGenuine

variable {k : Type u} [Field k] [CharZero k]
  (E : WeierstrassCurve k) [E.IsElliptic]
  {ell ell' : ℕ} (hell : 2 * ell' = ell) (hell' : 0 < ell')
  {M M' : AddSubgroup E.toAffine.Point} (hM : ∀ P ∈ M, 2 • P ∈ M')

/-- The SAME original scalar map, exposed as a k-algebra map between its
original native normalization rings. -/
def nativeInclusion : (galoisData E ell' M' false).R →ₐ[k]
    (galoisData E ell M false).R where
  toRingHom := (AffOrbicurve.ringMap (xG E)
    (geom_le_geom E (by decide : 0 < 2) hell hM)).toRingHom
  commutes' _ := rfl

/-- Both routes are the literal inclusion of the same original functions. -/
theorem nativeDivision_square (a : (galoisData E ell' M' false).R) :
    nativeDivisionInclusion E ell M (nativeInclusion E hell hM a) =
      divisionRingMap E (by decide : 0 < 2) hell hell'
        (nativeDivisionInclusion E ell' M' a) := rfl

include hell' in
/-- The actual quotient evaluation restricts to the actual doubled point. -/
theorem nativePointEvaluation_double (P : E.toAffine.Point)
    (hP : effLevel ell • P ≠ 0) (h2 : 2 • P ≠ 0)
    (hP' : effLevel ell' • (2 • P) ≠ 0) :
    (nativePointEvaluation E ell M P hP).comp (nativeInclusion E hell hM) =
      nativePointEvaluation E ell' M' (2 • P) hP' := by
  ext a
  change evaluation E ell P hP
      (nativeDivisionInclusion E ell M (nativeInclusion E hell hM a)) =
    evaluation E ell' (2 • P) hP' (nativeDivisionInclusion E ell' M' a)
  rw [nativeDivision_square E hell hell' hM]
  exact congrArg (fun f : DivRing E ell' →ₐ[k] k =>
    f (nativeDivisionInclusion E ell' M' a)) (evaluation_double E hell hell' P hP h2 hP')

/-- The exposed map is the ORIGINAL native cover scalar map. -/
theorem nativeInclusion_algebraMap (a : (galoisData E ell' M' false).R) :
    letI := nativeAlgebra E (by decide : 0 < 2) hell hM
    nativeInclusion E hell hM a =
      algebraMap (galoisData E ell' M' false).R (galoisData E ell M false).R a := rfl

end Iut.SourceFaithful.LocalTemperedNativeCoverPointRestriction

#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverPointRestriction.nativeDivision_square
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverPointRestriction.nativePointEvaluation_double
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverPointRestriction.nativeInclusion_algebraMap
