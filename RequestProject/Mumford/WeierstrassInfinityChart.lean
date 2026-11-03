module

public import RequestProject.Mumford.WeierstrassAffineRegularity
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# CP1: the actual Weierstrass point-at-infinity chart

The earlier affine differential ω = dx/(2y+a1*x+a3) was constructed
in the true Kähler module of the affine Z-chart of the curve.

At the infinity point [0:1:0] use coordinates x=X/Y, z=Z/Y.
The original equation, NEGATED to be monic in x, is

  G=x³+a2*x²*z+a4*x*z²+a6*z³-z-a1*x*z-a3*z².

The polynomial identities proved below are:
  G_x=3x²+2a2*x*z+a4*z²-a1*z,
  G_z=a2*x²+2a4*x*z+3a6*z²-1-a1*x-2a3*z,
  x*G_x+z*G_z=3G+z(2+a1*x+a3*z).

Thus in the original quotient G=0 the Euler relation is
  x*G_x+z*G_z=z(2+a1*x+a3*z).
At x=z=0, G=0 and G_z=-1. So the actual derivative open D(G_z)
contains the point at infinity.

The existing PlaneSmoothResidue.chartResidueEquiv constructs a genuine
Kähler-differential line frame on D(G_z), with no smoothness assumed
as a field or theorem-equality premise. On the chart the distinguished
differential is η=dx/G_z, normalized by residue 1.

This does NOT yet construct the Z/Y overlap algebra equivalence, global
proper-curve sheaf gluing, or the Hodge determinant/Mumford section.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
noncomputable section

open MvPolynomial KaehlerDifferential
open ArithCoh.Mumford.PlaneSmoothResidue

namespace ArithCoh.Mumford.WeierstrassChart

variable {R : Type*} [CommRing R]

/-- Original Weierstrass homogeneous cubic on the Y≠0 affine chart;
the variables are x=X/Y, z=Z/Y in that order. -/
def infinityEquation (a : WeierstrassChart R) : Ambient R :=
  X (0 : Fin 2) ^ 3 +
    C a.a2 * X (0 : Fin 2) ^ 2 * X (1 : Fin 2) +
    C a.a4 * X (0 : Fin 2) * X (1 : Fin 2) ^ 2 +
    C a.a6 * X (1 : Fin 2) ^ 3 -
    X (1 : Fin 2) - C a.a1 * X (0 : Fin 2) * X (1 : Fin 2) -
    C a.a3 * X (1 : Fin 2) ^ 2

theorem infinityEquation_pderiv_x (a : WeierstrassChart R) :
    pderiv (0 : Fin 2) (infinityEquation a) =
      3 * X (0 : Fin 2) ^ 2 +
        2 * C a.a2 * X (0 : Fin 2) * X (1 : Fin 2) +
        C a.a4 * X (1 : Fin 2) ^ 2 -
        C a.a1 * X (1 : Fin 2) := by
  unfold infinityEquation
  simp [pderiv_pow, pderiv_mul, pderiv_C_mul,
    pderiv_X_self,
    pderiv_X_of_ne (show (1 : Fin 2) ≠ (0 : Fin 2) by decide)] <;> ring

theorem infinityEquation_pderiv_z (a : WeierstrassChart R) :
    pderiv (1 : Fin 2) (infinityEquation a) =
      C a.a2 * X (0 : Fin 2) ^ 2 +
        2 * C a.a4 * X (0 : Fin 2) * X (1 : Fin 2) +
        3 * C a.a6 * X (1 : Fin 2) ^ 2 -
        1 - C a.a1 * X (0 : Fin 2) -
        2 * C a.a3 * X (1 : Fin 2) := by
  unfold infinityEquation
  simp [pderiv_pow, pderiv_mul, pderiv_C_mul,
    pderiv_X_self,
    pderiv_X_of_ne (show (0 : Fin 2) ≠ (1 : Fin 2) by decide)] <;> ring

/-- A weighted Euler calculation for the original Y-chart polynomial.
It is a literal equality in the polynomial algebra over arbitrary R;
NO division by 2, 3, or any discriminant is made. -/
theorem infinityEquation_euler (a : WeierstrassChart R) :
    X (0 : Fin 2) * pderiv 0 (infinityEquation a) +
      X (1 : Fin 2) * pderiv 1 (infinityEquation a) =
    3 * infinityEquation a +
      X (1 : Fin 2) * (2 + C a.a1 * X (0 : Fin 2) +
        C a.a3 * X (1 : Fin 2)) := by
  rw [infinityEquation_pderiv_x, infinityEquation_pderiv_z]
  unfold infinityEquation
  ring

/-- The affine point (x,z)=(0,0) lies on the genuine Y-chart cubic. -/
theorem infinityEquation_at_origin (a : WeierstrassChart R) :
    MvPolynomial.eval (fun _ : Fin 2 => (0 : R)) (infinityEquation a) = 0 := by
  simp [infinityEquation]

/-- The point at infinity lies in D(G_z), since G_z(0,0)=-1.
This works in characteristics 2 and 3 as well. -/
theorem infinityEquation_pderiv_z_at_origin (a : WeierstrassChart R) :
    MvPolynomial.eval (fun _ : Fin 2 => (0 : R))
      (pderiv (1 : Fin 2) (infinityEquation a)) = -1 := by
  rw [infinityEquation_pderiv_z]
  simp

/-- The true affine coordinate ring of the original Y-chart. -/
abbrev infinityAffineRing (a : WeierstrassChart R) :=
  PlaneRing R (infinityEquation a)

def infinityX (a : WeierstrassChart R) : infinityAffineRing a :=
  coordinate R (infinityEquation a) 0

def infinityZ (a : WeierstrassChart R) : infinityAffineRing a :=
  coordinate R (infinityEquation a) 1

def infinityPartialX (a : WeierstrassChart R) : infinityAffineRing a :=
  partialCoordinate R (infinityEquation a) 0

def infinityPartialZ (a : WeierstrassChart R) : infinityAffineRing a :=
  partialCoordinate R (infinityEquation a) 1

/-- The element z(2+a1*x+a3*z) appearing in the Euler relation. -/
def infinityJacobianFactor (a : WeierstrassChart R) : infinityAffineRing a :=
  2 + algebraMap R (infinityAffineRing a) a.a1 * infinityX a +
    algebraMap R (infinityAffineRing a) a.a3 * infinityZ a

/-- The actual Euler relation inside the ORIGINAL quotient ring,
not just in a formal polynomial with the equation set to zero. -/
theorem infinityEuler_quotient (a : WeierstrassChart R) :
    infinityX a * infinityPartialX a +
      infinityZ a * infinityPartialZ a =
        infinityZ a * infinityJacobianFactor a := by
  have h := congrArg
    (Ideal.Quotient.mk (Ideal.span {infinityEquation a}))
      (infinityEquation_euler a)
  have hzero :
      (Ideal.Quotient.mk (Ideal.span {infinityEquation a})
        (infinityEquation a) : infinityAffineRing a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
  simpa only [infinityX, infinityZ, infinityPartialX, infinityPartialZ,
    infinityJacobianFactor, coordinate, partialCoordinate,
    map_add, map_mul, map_ofNat, hzero, mul_zero, zero_add,
    MvPolynomial.algebraMap_eq, Ideal.Quotient.algebraMap_eq] using h

/-- The actual first fundamental Kähler sequence supplies
G_x dx + G_z dz = 0 without a smoothness hypothesis. -/
theorem infinityDifferential_relation (a : WeierstrassChart R) :
    infinityPartialX a • D R (infinityAffineRing a) (infinityX a) +
      infinityPartialZ a • D R (infinityAffineRing a) (infinityZ a) = 0 := by
  let G := infinityEquation a
  have hdf : formsMap R G (df R G) = 0 :=
    (LinearMap.mem_ker.mp (df_mem_ker R G))
  have hframe :
      df R G =
        partialCoordinate R G 0 • PlaneSmoothResidue.formsBasis R G 0 +
        partialCoordinate R G 1 • PlaneSmoothResidue.formsBasis R G 1 := by
    apply (PlaneSmoothResidue.formsBasis R G).repr.injective
    ext i
    simp only [map_add, map_smul, Module.Basis.repr_self,
      PlaneSmoothResidue.formsBasis_repr_df, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul]
    fin_cases i <;> simp
  rw [hframe, map_add, map_smul, map_smul, formsMap_basis,
    formsMap_basis] at hdf
  exact hdf

/-- Elementary differential cancellation used with the ACTUAL
Euler identity and the ACTUAL defining-equation differential below.
It does not posit any comparison map between geometric lines. -/
private theorem clearedFractionDifferential
    {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (x z p q j : A) (dx dz : M)
    (hEuler : x * p + z * q = z * j)
    (hDiff : p • dx + q • dz = 0) :
    q • (z • dx - x • dz) = (z * j) • dx := by
  have hz : q • dz = -(p • dx) :=
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hDiff)
  calc
    q • (z • dx - x • dz) =
        (z * q) • dx - x • (q • dz) := by
      simp only [smul_sub, smul_smul]
      rw [mul_comm q z, mul_comm q x]
    _ = (z * q) • dx + (x * p) • dx := by
      rw [hz, smul_neg, sub_neg_eq_add, smul_smul]
    _ = (x * p + z * q) • dx := by
      rw [add_smul]
      abel
    _ = (z * j) • dx := by rw [hEuler]

/-- **Cleared-denominator differential overlap identity** in the
ORIGINAL quotient's Kähler module Ω[R[x,z]/(G)/R].

On the overlap of the two Weierstrass projective charts the rational
coordinates would satisfy old_x=x/z and old_y=1/z. Their differential
has numerator z dx - x dz and denominator z J. This theorem proves

  G_z (z dx - x dz) = z J dx,

with no fractions or nonexistent gluing maps: both sides are actual
elements of Ω on the Y-chart. Together with G_z invertible on D(G_z),
this is precisely the local algebra needed to compare
dx_old/(2 old_y+a1 old_x+a3) with dx/G_z. -/
theorem infinityOverlap_cleared_differential (a : WeierstrassChart R) :
    infinityPartialZ a •
      (infinityZ a • D R (infinityAffineRing a) (infinityX a) -
        infinityX a • D R (infinityAffineRing a) (infinityZ a)) =
    (infinityZ a * infinityJacobianFactor a) •
      D R (infinityAffineRing a) (infinityX a) := by
  exact clearedFractionDifferential
    (infinityX a) (infinityZ a)
    (infinityPartialX a) (infinityPartialZ a)
    (infinityJacobianFactor a)
    (D R (infinityAffineRing a) (infinityX a))
    (D R (infinityAffineRing a) (infinityZ a))
    (infinityEuler_quotient a) (infinityDifferential_relation a)

/-- The genuine open neighborhood of infinity on which G_z is a unit. -/
abbrev infinityDerivativeOpen (a : WeierstrassChart R) :=
  DerivativeChart R (infinityEquation a)

/-- A **constructed** linear equivalence of the original Kähler
differential module over the infinity derivative open with its ring.
The input is the defining polynomial; no free line comparison is
supplied as a hypothesis. -/
noncomputable def infinityDifferentialFrame (a : WeierstrassChart R) :
    infinityDerivativeOpen a ≃ₗ[infinityDerivativeOpen a]
      Ω[infinityDerivativeOpen a⁄R] :=
  (chartResidueEquiv R (infinityEquation a)).symm

/-- The distinguished geometric differential has residue coefficient 1
for the original Y-chart equation G. -/
theorem infinityDifferentialFrame_residue (a : WeierstrassChart R) :
    (chartResidueEquiv R (infinityEquation a))
      (infinityDifferentialFrame a 1) = 1 :=
  (chartResidueEquiv R (infinityEquation a)).apply_symm_apply 1

/-- The frame is the actual regular differential dx/G_z on D(G_z):
G_z times the distinguished differential is precisely dx
in the true Kähler module of the localized original quotient. -/
theorem infinityDifferentialFrame_dx (a : WeierstrassChart R) :
    (chartPartial R (infinityEquation a) 1) •
      infinityDifferentialFrame a 1 =
      D R (infinityDerivativeOpen a)
        (chartCoordinate R (infinityEquation a) 0) := by
  apply (chartResidueEquiv R (infinityEquation a)).injective
  rw [map_smul, infinityDifferentialFrame_residue,
    chartResidueEquiv_du]
  simp only [smul_eq_mul, mul_one]

/-- The differential line is genuinely free of rank one on this
neighborhood of the point at infinity, with its explicit frame. -/
theorem infinityDifferentialFrame_bijective (a : WeierstrassChart R) :
    Function.Bijective (infinityDifferentialFrame a) :=
  (infinityDifferentialFrame a).bijective

end ArithCoh.Mumford.WeierstrassChart
