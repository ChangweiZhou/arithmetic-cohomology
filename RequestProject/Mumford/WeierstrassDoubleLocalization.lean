module

public import RequestProject.Mumford.WeierstrassOverlapInfinityFrame
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# CP1: canonical comparison of the two orders of localization

Let B=R[u,z]/(G) be the ORIGINAL infinity-chart quotient and q=G_z.
The earlier overlap uses T_zq=(B_z)_q. The independently constructed
infinity neighborhood is B_q and its intersection with Z!=0 is
T_qz=(B_q)_z.

Both are localizations of B at the SAME element z*q.
Mathlib's IsLocalization.Away.mul and mul' establish this directly.
Thus the canonical IsLocalization.algEquiv compares the original
coordinate rings without any chosen map, scalar or Picard identity.

We transport the previously constructed source Hodge differential
over that equivalence and compare with the original infinity
Kähler frame restricted from B_q. These are actual elements of
Omega[T_qz/R], not conditional comparison maps between arbitrary
line objects. Original Z affine smoothness remains explicit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open KaehlerDifferential
open ArithCoh.Mumford.PlaneSmoothResidue

namespace ArithCoh.Mumford.WeierstrassChart

variable {R : Type*} [CommRing R] (a : WeierstrassChart R)

private abbrev B := infinityAffineRing a
private abbrev Bq := infinityDerivativeOpen a

/-- The new order: first invert the ORIGINAL derivative G_z,
then invert the ORIGINAL projective overlap coordinate z. -/
abbrev infinityDerivativeThenZ :=
  Localization.Away
    (algebraMap (B a) (Bq a) (infinityZ a))

/-- The existing order: first invert z and then the image of G_z. -/
abbrev infinityZThenDerivative := infinityOverlapNeighborhood a

/-- The canonical B-algebra equivalence. The first ring is localized
at z*G_z by Away.mul', the second by Away.mul; no algebra map is
a theorem premise or a choice in this definition. -/
noncomputable def doubleLocalizationEquiv :
    infinityZThenDerivative a ≃ₐ[B a] infinityDerivativeThenZ a := by
  letI : IsLocalization.Away
      (infinityZ a * infinityPartialZ a) (infinityZThenDerivative a) :=
    IsLocalization.Away.mul' (yOverlap a) (infinityZThenDerivative a)
      (infinityZ a) (infinityPartialZ a)
  letI : IsLocalization.Away
      (infinityZ a * infinityPartialZ a) (infinityDerivativeThenZ a) :=
    IsLocalization.Away.mul (Bq a) (infinityDerivativeThenZ a)
      (infinityPartialZ a) (infinityZ a)
  exact IsLocalization.algEquiv
    (Submonoid.powers (infinityZ a * infinityPartialZ a)) _ _

/-- Identity on every original Y-chart element. -/
theorem doubleLocalizationEquiv_original (b : B a) :
    doubleLocalizationEquiv a
      (algebraMap (B a) (infinityZThenDerivative a) b) =
    algebraMap (B a) (infinityDerivativeThenZ a) b :=
  (doubleLocalizationEquiv a).commutes b

/-- The original x coordinate and Jacobian in the reverse order. -/
def derivativeThenZ_X : infinityDerivativeThenZ a :=
  algebraMap (Bq a) (infinityDerivativeThenZ a)
    (chartCoordinate R (infinityEquation a) 0)

def derivativeThenZ_Gz : infinityDerivativeThenZ a :=
  algebraMap (Bq a) (infinityDerivativeThenZ a)
    (chartPartial R (infinityEquation a) 1)

theorem derivativeThenZ_X_eq :
    derivativeThenZ_X a =
      algebraMap (B a) (infinityDerivativeThenZ a) (infinityX a) := by
  unfold derivativeThenZ_X
  change algebraMap (Bq a) (infinityDerivativeThenZ a)
    (algebraMap (B a) (Bq a) (infinityX a)) = _
  rw [← IsScalarTower.algebraMap_apply (B a) (Bq a)
    (infinityDerivativeThenZ a)]

theorem derivativeThenZ_Gz_eq :
    derivativeThenZ_Gz a =
      algebraMap (B a) (infinityDerivativeThenZ a) (infinityPartialZ a) := by
  unfold derivativeThenZ_Gz
  change algebraMap (Bq a) (infinityDerivativeThenZ a)
    (algebraMap (B a) (Bq a) (infinityPartialZ a)) = _
  rw [← IsScalarTower.algebraMap_apply (B a) (Bq a)
    (infinityDerivativeThenZ a)]

/-- Both original x coordinates agree under the canonical equivalence. -/
theorem doubleLocalizationEquiv_x :
    doubleLocalizationEquiv a (infinityOverlapX a) = derivativeThenZ_X a := by
  change doubleLocalizationEquiv a
      (algebraMap (yOverlap a) (infinityZThenDerivative a)
        (algebraMap (B a) (yOverlap a) (infinityX a))) = _
  rw [← IsScalarTower.algebraMap_apply (B a) (yOverlap a)
    (infinityZThenDerivative a)]
  rw [doubleLocalizationEquiv_original, derivativeThenZ_X_eq]

/-- The same identity for the original vertical Jacobian G_z. -/
theorem doubleLocalizationEquiv_Gz :
    doubleLocalizationEquiv a (infinityOverlapGz a) =
      derivativeThenZ_Gz a := by
  change doubleLocalizationEquiv a
      (algebraMap (yOverlap a) (infinityZThenDerivative a)
        (algebraMap (B a) (yOverlap a) (infinityPartialZ a))) = _
  rw [← IsScalarTower.algebraMap_apply (B a) (yOverlap a)
    (infinityZThenDerivative a)]
  rw [doubleLocalizationEquiv_original, derivativeThenZ_Gz_eq]

/-- Independent original infinity differential, restricted to T_qz
by the actual Kähler differential map. -/
noncomputable def originalInfinityFrameOnDerivativeThenZ :
    Ω[infinityDerivativeThenZ a⁄R] :=
  KaehlerDifferential.map R R (Bq a) (infinityDerivativeThenZ a)
    (infinityDifferentialFrame a 1)

/-- It satisfies the original infinity derivative normalization. -/
theorem originalInfinityFrameOnDerivativeThenZ_dx :
    derivativeThenZ_Gz a • originalInfinityFrameOnDerivativeThenZ a =
      KaehlerDifferential.D R (infinityDerivativeThenZ a)
        (derivativeThenZ_X a) := by
  have h := congrArg
    (KaehlerDifferential.map R R (Bq a) (infinityDerivativeThenZ a))
    (infinityDifferentialFrame_dx a)
  simpa only [map_smul, KaehlerDifferential.map_D,
    originalInfinityFrameOnDerivativeThenZ, derivativeThenZ_Gz,
    derivativeThenZ_X] using h

section OriginalSmoothAffine

variable [Algebra.FormallySmooth R (affineRing a)]

/-- The algebra structure is induced by the ACTUAL canonical
double-localization algebra equivalence. -/
private noncomputable def compareAlgebra :
    Algebra (infinityZThenDerivative a) (infinityDerivativeThenZ a) :=
  (doubleLocalizationEquiv a).toRingHom.toAlgebra

local instance : Algebra (infinityZThenDerivative a) (infinityDerivativeThenZ a) :=
  compareAlgebra a

local instance : IsScalarTower R (infinityZThenDerivative a)
    (infinityDerivativeThenZ a) :=
  IsScalarTower.of_algebraMap_eq'
    ((doubleLocalizationEquiv a).restrictScalars R).comp_algebraMap.symm

/-- The SAME affine Hodge differential moved through the canonical
localization-order equivalence, not a newly selected frame. -/
noncomputable def affineHodgeOnDerivativeThenZ :
    Ω[infinityDerivativeThenZ a⁄R] :=
  KaehlerDifferential.map R R
    (infinityZThenDerivative a) (infinityDerivativeThenZ a)
    (genuineAffineFrameOnInfinity a)

/-- The transported affine Hodge differential has the same
original normalization on the reverse order. -/
theorem affineHodgeOnDerivativeThenZ_dx :
    derivativeThenZ_Gz a • affineHodgeOnDerivativeThenZ a =
      KaehlerDifferential.D R (infinityDerivativeThenZ a)
        (derivativeThenZ_X a) := by
  have h := congrArg
    (KaehlerDifferential.map R R
      (infinityZThenDerivative a) (infinityDerivativeThenZ a))
    (genuineAffineFrame_normalization a)
  simpa only [map_smul, KaehlerDifferential.map_D,
    doubleLocalizationEquiv_Gz, doubleLocalizationEquiv_x,
    affineHodgeOnDerivativeThenZ] using h

/-- The original Jacobian is invertible, having been inverted in B_q. -/
noncomputable def derivativeThenZ_GzInv : infinityDerivativeThenZ a :=
  algebraMap (Bq a) (infinityDerivativeThenZ a)
    (IsLocalization.Away.invSelf (infinityPartialZ a))

theorem derivativeThenZ_Gz_mul_inv :
    derivativeThenZ_Gz a * derivativeThenZ_GzInv a = 1 := by
  unfold derivativeThenZ_Gz derivativeThenZ_GzInv
  rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]

/-- Equality of TWO original Kähler differential constructions on
the ACTUAL projective overlap, after canonical comparison of
localization orders. No arbitrary Hodge-line comparison map enters. -/
theorem affineHodge_eq_originalInfinityFrame :
    affineHodgeOnDerivativeThenZ a =
      originalInfinityFrameOnDerivativeThenZ a := by
  have hEq : derivativeThenZ_Gz a • affineHodgeOnDerivativeThenZ a =
      derivativeThenZ_Gz a • originalInfinityFrameOnDerivativeThenZ a :=
    (affineHodgeOnDerivativeThenZ_dx a).trans
      (originalInfinityFrameOnDerivativeThenZ_dx a).symm
  have hUnit : derivativeThenZ_GzInv a * derivativeThenZ_Gz a = 1 := by
    rw [mul_comm, derivativeThenZ_Gz_mul_inv]
  calc
    affineHodgeOnDerivativeThenZ a =
      (derivativeThenZ_GzInv a * derivativeThenZ_Gz a) •
        affineHodgeOnDerivativeThenZ a := by rw [hUnit, one_smul]
    _ = derivativeThenZ_GzInv a •
        (derivativeThenZ_Gz a • affineHodgeOnDerivativeThenZ a) := by
          rw [smul_smul]
    _ = derivativeThenZ_GzInv a •
        (derivativeThenZ_Gz a • originalInfinityFrameOnDerivativeThenZ a) := by
          rw [hEq]
    _ = originalInfinityFrameOnDerivativeThenZ a := by
          rw [← smul_smul, hUnit, one_smul]

end OriginalSmoothAffine
end ArithCoh.Mumford.WeierstrassChart
