module

public import RequestProject.Mumford.WeierstrassOverlapAlgEquiv

/-!
# CP1: true Kähler differentials of the actual Z/Y overlap fractions

The preceding module constructs
  actualWeierstrassOverlap : A_y ≃ₐ[R] B_z
from the original quotient equations. On the B_z side this module
computes the ACTUAL Kähler differentials of x_Z=u/z and y_Z=1/z.

No fractions are postulated as formal symbols: inverse elements
are the original IsLocalization.Away.invSelf; their derivatives
follow from z * invSelf(z)=1 by the derivation Leibniz identity.

The earlier original-quotient Euler/Kähler identity is transported
into Ω[B_z/R] through KaehlerDifferential.map, producing the
cleared-down relation
    G_z * d(u/z) = (J/z) * du
with J=2+a1*u+a3*z.
This is the decisive differential compatibility for the normalized
infinity frame, without division by J or by the discriminant.

Full geometric gluing also requires restricting to D(G_z), using
the source affine Hodge differential and its smoothness frame;
no unconditional global Hodge determinant or Mumford section is
asserted here.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open KaehlerDifferential

namespace ArithCoh.Mumford.WeierstrassChart

variable {R : Type*} [CommRing R] (a : WeierstrassChart R)

/-- Actual images of the Y-chart's vertical Jacobian data in its
localization, not auxiliary formal chart coordinates. -/
def yGx : yOverlap a :=
  algebraMap (infinityAffineRing a) (yOverlap a) (infinityPartialX a)

def yGz : yOverlap a :=
  algebraMap (infinityAffineRing a) (yOverlap a) (infinityPartialZ a)

def yJ : yOverlap a :=
  algebraMap (infinityAffineRing a) (yOverlap a) (infinityJacobianFactor a)

/-- The true Kähler derivation on the Y-chart overlap. -/
abbrev dY : Derivation R (yOverlap a) Ω[yOverlap a⁄R] :=
  KaehlerDifferential.D R (yOverlap a)

/-- Differentiating z * z⁻¹ = 1 in the actual localization gives
d(z⁻¹)=-z⁻² dz, with no field or smoothness hypothesis. -/
theorem d_yZinv :
    dY a (yZinv a) =
      -((yZinv a) ^ 2 • dY a (yZ a)) := by
  have h :
      yZ a • dY a (yZinv a) +
        yZinv a • dY a (yZ a) = 0 := by
    have h0 := congrArg (dY a) (yZ_mul_inv a)
    simpa only [Derivation.leibniz, Derivation.map_one_eq_zero] using h0
  have hstep : yZ a • dY a (yZinv a) =
      -(yZinv a • dY a (yZ a)) :=
    eq_neg_of_add_eq_zero_left h
  calc
    dY a (yZinv a) =
        (yZinv a * yZ a) • dY a (yZinv a) := by
          rw [mul_comm (yZinv a), yZ_mul_inv, one_smul]
    _ = yZinv a • (yZ a • dY a (yZinv a)) := by
          rw [smul_smul]
    _ = yZinv a • (-(yZinv a • dY a (yZ a))) := by
          rw [hstep]
    _ = -((yZinv a) ^ 2 • dY a (yZ a)) := by
          rw [smul_neg, smul_smul, pow_two]

/-- Differentiating the ACTUAL fraction u/z. The numerator is the
ordinary Kähler wedge-numerator z du - u dz, divided by z². -/
theorem d_yX_over_yZ :
    dY a (yX a * yZinv a) =
      (yZinv a) ^ 2 •
        (yZ a • dY a (yX a) -
          yX a • dY a (yZ a)) := by
  have hwu : yZinv a * yZ a = 1 := by
    rw [mul_comm, yZ_mul_inv]
  have hw2 : (yZinv a) ^ 2 * yZ a = yZinv a := by
    calc
      (yZinv a) ^ 2 * yZ a =
          yZinv a * (yZinv a * yZ a) := by ring
      _ = yZinv a := by rw [hwu, mul_one]
  calc
    dY a (yX a * yZinv a) =
        yX a • dY a (yZinv a) +
          yZinv a • dY a (yX a) := by
            exact (dY a).leibniz _ _
    _ = yZinv a • dY a (yX a) -
          (yX a * (yZinv a) ^ 2) • dY a (yZ a) := by
            rw [d_yZinv, smul_neg, smul_smul]
            abel
    _ = ((yZinv a) ^ 2 * yZ a) • dY a (yX a) -
          ((yZinv a) ^ 2 * yX a) • dY a (yZ a) := by
            rw [hw2, mul_comm ((yZinv a) ^ 2) (yX a)]
    _ = (yZinv a) ^ 2 •
          (yZ a • dY a (yX a) -
            yX a • dY a (yZ a)) := by
            rw [smul_sub, smul_smul, smul_smul]

/-- The original Y-chart cotangent/Euler identity is transported
to the genuine localization. The map is the repository's
KaehlerDifferential.map, whose behavior on D is already proved
in Mathlib. -/
theorem infinity_overlap_localized :
    yGz a •
      (yZ a • dY a (yX a) - yX a • dY a (yZ a)) =
        (yZ a * yJ a) • dY a (yX a) := by
  have h := congrArg
    (KaehlerDifferential.map R R (infinityAffineRing a) (yOverlap a))
    (infinityOverlap_cleared_differential a)
  simp only [yGz, yJ, yX, yZ, dY, ← map_mul, algebraMap_smul]
  simpa only [map_smul, map_sub, KaehlerDifferential.map_D] using h

/-- The original defining equation's Kähler relation after mapping
from the genuine Y-chart quotient to its localization. -/
theorem infinity_differential_localized :
    yGx a • dY a (yX a) +
      yGz a • dY a (yZ a) = 0 := by
  have h := congrArg
    (KaehlerDifferential.map R R (infinityAffineRing a) (yOverlap a))
    (infinityDifferential_relation a)
  simp only [yGx, yGz, yX, yZ, dY, algebraMap_smul]
  simpa only [map_add, map_smul, map_zero, KaehlerDifferential.map_D] using h

/-- The other projective coordinate has derivative
d(1/z) = -z⁻² dz. Applying the original cotangent equation removes
dz and yields the positive horizontal Jacobian factor. -/
theorem infinity_overlap_dy :
    yGz a • dY a (yZinv a) =
      ((yZinv a) ^ 2 * yGx a) • dY a (yX a) := by
  have h : yGz a • dY a (yZ a) =
      -(yGx a • dY a (yX a)) :=
    eq_neg_of_add_eq_zero_left
      ((add_comm _ _).trans (infinity_differential_localized a))
  rw [d_yZinv]
  calc
    yGz a • (-((yZinv a) ^ 2 • dY a (yZ a))) =
        -((yZinv a) ^ 2 • (yGz a • dY a (yZ a))) := by
          rw [smul_neg, smul_smul, smul_smul]
          congr 1
          ring_nf
    _ = -((yZinv a) ^ 2 • (-(yGx a • dY a (yX a)))) := by
          rw [h]
    _ = ((yZinv a) ^ 2 * yGx a) • dY a (yX a) := by
          rw [smul_neg, neg_neg, smul_smul]

/-- The target derivative of the *actual* projective overlap x=u/z,
after clearing only G_z, becomes (J/z)*du. No division by the
possibly vanishing Jacobian factor J is performed. -/
theorem infinity_overlap_dx :
    yGz a • dY a (yX a * yZinv a) =
      (yZinv a * yJ a) • dY a (yX a) := by
  rw [d_yX_over_yZ, smul_smul]
  have h := infinity_overlap_localized a
  rw [mul_comm (yGz a) ((yZinv a) ^ 2)]
  rw [← smul_smul]
  rw [h]
  rw [smul_smul]
  congr 1
  have hcoeff : (yZinv a) ^ 2 * yZ a = yZinv a := by
    calc
      (yZinv a) ^ 2 * yZ a =
          yZinv a * (yZinv a * yZ a) := by ring
      _ = yZinv a := by rw [mul_comm (yZinv a) (yZ a), yZ_mul_inv, mul_one]
  calc
    (yZinv a) ^ 2 * (yZ a * yJ a) =
        ((yZinv a) ^ 2 * yZ a) * yJ a := by ring
    _ = yZinv a * yJ a := by rw [hcoeff]

end ArithCoh.Mumford.WeierstrassChart
