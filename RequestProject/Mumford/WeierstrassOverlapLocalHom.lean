module

public import RequestProject.Mumford.WeierstrassProjectiveOverlapEquation
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The ACTUAL localized Weierstrass Z/Y quotient-ring maps

This module constructs maps between the original rings, not a pair of
unrelated comparison-line models.

    A = R[x,y]/(F), B = R[u,z]/(G)
    AZ = Localization.Away (y : A)
    BY = Localization.Away (z : B).

The projective coordinate change is

    A → BY : x ↦ u/z,   y ↦ 1/z
    B → AZ : u ↦ x/y,   z ↦ 1/y.

The actual equation-preservation checks use the earlier original
projective_overlap_equation, transported to arbitrary commutative
R-algebras. In particular, their images are zero in the genuine
localization of the OTHER original quotient ring, not in an
auxiliary parameter ring. The resulting algebra maps on AZ and BY
are constructed through `awayLiftAlgHom`, the `AlgHom` form of
the universal property of `Localization.Away`.

Proving the two maps compose to the identity, and naturality of
the Kähler differential module under that equivalence, are the
remaining tasks addressed after these construction lemmas.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

open MvPolynomial
open ArithCoh.Mumford.PlaneSmoothResidue

namespace ArithCoh.Mumford.WeierstrassChart

variable {R : Type*} [CommRing R]

/-- Actual localized coordinate rings of the two affine charts. -/
abbrev zOverlap (a : WeierstrassChart R) := Localization.Away (affineY a)
abbrev yOverlap (a : WeierstrassChart R) := Localization.Away (infinityZ a)

/-- Image of a Weierstrass coefficient tuple under a ring homomorphism. -/
def mapCoefficients {S : Type*} [CommRing S] (f : R →+* S)
    (a : WeierstrassChart R) : WeierstrassChart S where
  a1 := f a.a1
  a2 := f a.a2
  a3 := f a.a3
  a4 := f a.a4
  a6 := f a.a6

/-- Evaluation of the original Z equation in an arbitrary algebra. -/
private theorem affine_aeval
    {S : Type*} [CommRing S] [Algebra R S]
    (a : WeierstrassChart R) (x y : S) :
    MvPolynomial.aeval ![x, y] (affineEquation a) =
      x ^ 3 + algebraMap R S a.a2 * x ^ 2 +
        algebraMap R S a.a4 * x + algebraMap R S a.a6 -
        y ^ 2 - algebraMap R S a.a1 * x * y -
        algebraMap R S a.a3 * y := by
  simp [affineEquation, MvPolynomial.aeval_X]
  ring

/-- Evaluation of the original Y equation in an arbitrary algebra. -/
private theorem infinity_aeval
    {S : Type*} [CommRing S] [Algebra R S]
    (a : WeierstrassChart R) (x z : S) :
    MvPolynomial.aeval ![x, z] (infinityEquation a) =
      x ^ 3 + algebraMap R S a.a2 * x ^ 2 * z +
        algebraMap R S a.a4 * x * z ^ 2 +
        algebraMap R S a.a6 * z ^ 3 -
        z - algebraMap R S a.a1 * x * z -
        algebraMap R S a.a3 * z ^ 2 := by
  simp [infinityEquation, MvPolynomial.aeval_X]

/-- The prior cleared-denominator projective equation, now at the
actual universal-polynomial algebra-evaluation level. -/
theorem projective_overlap_aeval
    {S : Type*} [CommRing S] [Algebra R S]
    (a : WeierstrassChart R) (x z w : S) (hzw : z * w = 1) :
    z ^ 3 * MvPolynomial.aeval ![x * w, w] (affineEquation a) =
      MvPolynomial.aeval ![x, z] (infinityEquation a) := by
  have h := projective_overlap_equation
    (mapCoefficients (algebraMap R S) a) x z w hzw
  rw [affineEquation_eval, infinityEquation_eval] at h
  simpa only [affine_aeval, infinity_aeval, mapCoefficients] using h

/-- The defining equation maps to zero in its ACTUAL quotient, before
localization. Uses the universal algebra map on the original
MvPolynomial; no free coordinate relations are stipulated. -/
private theorem aeval_quotient_zero (F : Ambient R) :
    (MvPolynomial.aeval (fun i : Fin 2 => coordinate R F i) F :
      PlaneRing R F) = 0 := by
  let φ : Ambient R →ₐ[R] PlaneRing R F :=
    Ideal.Quotient.mkₐ R (Ideal.span {F})
  have hφ := MvPolynomial.aeval_unique φ
  have hcoord : (⇑φ ∘ MvPolynomial.X) =
      (fun i : Fin 2 => coordinate R F i) := rfl
  rw [hcoord] at hφ
  rw [← hφ]
  change Ideal.Quotient.mk (Ideal.span {F}) F = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton F))

/-- The same original equation after localization, not a new equation
hypothesis about that localization. -/
private theorem aeval_localization_zero (F : Ambient R)
    (t : PlaneRing R F) :
    (MvPolynomial.aeval
      (fun i : Fin 2 =>
        algebraMap (PlaneRing R F) (Localization.Away t)
          (coordinate R F i)) F : Localization.Away t) = 0 := by
  let φ : PlaneRing R F →ₐ[R] Localization.Away t :=
    IsScalarTower.toAlgHom R (PlaneRing R F) (Localization.Away t)
  have h := MvPolynomial.comp_aeval_apply
    (f := fun i : Fin 2 => coordinate R F i) φ F
  change φ ((MvPolynomial.aeval (fun i : Fin 2 => coordinate R F i)) F) =
    (MvPolynomial.aeval
      (fun i : Fin 2 =>
        algebraMap (PlaneRing R F) (Localization.Away t)
          (coordinate R F i)) F)
    at h
  rw [← h, aeval_quotient_zero, map_zero]

/-- Images of the original Y-chart generators in their localization. -/
def yX (a : WeierstrassChart R) : yOverlap a :=
  algebraMap (infinityAffineRing a) (yOverlap a) (infinityX a)

def yZ (a : WeierstrassChart R) : yOverlap a :=
  algebraMap (infinityAffineRing a) (yOverlap a) (infinityZ a)

noncomputable def yZinv (a : WeierstrassChart R) : yOverlap a :=
  IsLocalization.Away.invSelf (infinityZ a)

theorem yZ_mul_inv (a : WeierstrassChart R) : yZ a * yZinv a = 1 :=
  IsLocalization.Away.mul_invSelf (infinityZ a)

/-- Images of the original Z-chart generators in their localization. -/
def zX (a : WeierstrassChart R) : zOverlap a :=
  algebraMap (affineRing a) (zOverlap a) (affineX a)

def zY (a : WeierstrassChart R) : zOverlap a :=
  algebraMap (affineRing a) (zOverlap a) (affineY a)

noncomputable def zYinv (a : WeierstrassChart R) : zOverlap a :=
  IsLocalization.Away.invSelf (affineY a)

theorem zY_mul_inv (a : WeierstrassChart R) : zY a * zYinv a = 1 :=
  IsLocalization.Away.mul_invSelf (affineY a)

/-- The genuine Y-localized original ring kills the Z-chart equation
under x ↦ u/z and y ↦ 1/z. -/
theorem affineEquation_yOverlap_zero (a : WeierstrassChart R) :
    (MvPolynomial.aeval ![yX a * yZinv a, yZinv a]
      (affineEquation a) : yOverlap a) = 0 := by
  have hbase :
      (MvPolynomial.aeval ![yX a, yZ a]
        (infinityEquation a) : yOverlap a) = 0 := by
    have h := aeval_localization_zero (infinityEquation a) (infinityZ a)
    have hcoords :
        (fun i : Fin 2 =>
          algebraMap (infinityAffineRing a) (yOverlap a)
            (coordinate R (infinityEquation a) i)) =
          ![yX a, yZ a] := by
      funext i
      fin_cases i <;> rfl
    simpa only [hcoords] using h
  have hprod := projective_overlap_aeval a (yX a) (yZ a)
    (yZinv a) (yZ_mul_inv a)
  rw [hbase] at hprod
  have hunit : (yZinv a) ^ 3 * (yZ a) ^ 3 = 1 := by
    rw [← mul_pow, mul_comm (yZinv a) (yZ a), yZ_mul_inv, one_pow]
  calc
    MvPolynomial.aeval ![yX a * yZinv a, yZinv a]
      (affineEquation a) =
        ((yZinv a) ^ 3 * (yZ a) ^ 3) *
          MvPolynomial.aeval ![yX a * yZinv a, yZinv a]
            (affineEquation a) := by rw [hunit, one_mul]
    _ = (yZinv a) ^ 3 *
          ((yZ a) ^ 3 *
            MvPolynomial.aeval ![yX a * yZinv a, yZinv a]
              (affineEquation a)) := by ring
    _ = 0 := by rw [hprod, mul_zero]

/-- The genuine Z-localized original ring kills the Y-chart equation
under u ↦ x/y and z ↦ 1/y. -/
theorem infinityEquation_zOverlap_zero (a : WeierstrassChart R) :
    (MvPolynomial.aeval ![zX a * zYinv a, zYinv a]
      (infinityEquation a) : zOverlap a) = 0 := by
  have hbase :
      (MvPolynomial.aeval ![zX a, zY a]
        (affineEquation a) : zOverlap a) = 0 := by
    have h := aeval_localization_zero (affineEquation a) (affineY a)
    have hcoords :
        (fun i : Fin 2 =>
          algebraMap (affineRing a) (zOverlap a)
            (coordinate R (affineEquation a) i)) =
          ![zX a, zY a] := by
      funext i
      fin_cases i <;> rfl
    simpa only [hcoords] using h
  have hwu : zYinv a * zY a = 1 := by
    rw [mul_comm, zY_mul_inv]
  have hprod := projective_overlap_aeval a
    (zX a * zYinv a) (zYinv a) (zY a) hwu
  have hcoord : (zX a * zYinv a) * zY a = zX a := by
    calc
      (zX a * zYinv a) * zY a =
          zX a * (zYinv a * zY a) := by ring
      _ = zX a := by rw [hwu, mul_one]
  rw [hcoord, hbase, mul_zero] at hprod
  exact hprod.symm

/-- An ACTUAL map of the original quotient rings into the other
chart's localization. The relation is derived above, not assumed. -/
noncomputable def affineToInfinityLocalization (a : WeierstrassChart R) :
    affineRing a →ₐ[R] yOverlap a :=
  Ideal.Quotient.liftₐ (Ideal.span {affineEquation a})
    (MvPolynomial.aeval ![yX a * yZinv a, yZinv a]) (by
      intro p hp
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
      rw [map_mul, affineEquation_yOverlap_zero, mul_zero])

/-- Map on the original x coordinate. -/
@[simp] theorem affineToInfinityLocalization_x (a : WeierstrassChart R) :
    affineToInfinityLocalization a (affineX a) = yX a * yZinv a := by
  change (MvPolynomial.aeval ![yX a * yZinv a, yZinv a])
    (MvPolynomial.X (0 : Fin 2)) = _
  simp

/-- Map on the original y coordinate. -/
@[simp] theorem affineToInfinityLocalization_y (a : WeierstrassChart R) :
    affineToInfinityLocalization a (affineY a) = yZinv a := by
  change (MvPolynomial.aeval ![yX a * yZinv a, yZinv a])
    (MvPolynomial.X (1 : Fin 2)) = _
  simp

/-- The element localized at in the Z-chart is sent to an ACTUAL
unit in the other chart. -/
theorem affineToInfinityLocalization_y_isUnit (a : WeierstrassChart R) :
    IsUnit (affineToInfinityLocalization a (affineY a)) := by
  rw [affineToInfinityLocalization_y]
  apply IsUnit.of_mul_eq_one (yZ a)
  rw [mul_comm, yZ_mul_inv]

/-- The reverse ACTUAL quotient map. -/
noncomputable def infinityToAffineLocalization (a : WeierstrassChart R) :
    infinityAffineRing a →ₐ[R] zOverlap a :=
  Ideal.Quotient.liftₐ (Ideal.span {infinityEquation a})
    (MvPolynomial.aeval ![zX a * zYinv a, zYinv a]) (by
      intro p hp
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
      rw [map_mul, infinityEquation_zOverlap_zero, mul_zero])

@[simp] theorem infinityToAffineLocalization_x (a : WeierstrassChart R) :
    infinityToAffineLocalization a (infinityX a) = zX a * zYinv a := by
  change (MvPolynomial.aeval ![zX a * zYinv a, zYinv a])
    (MvPolynomial.X (0 : Fin 2)) = _
  simp

@[simp] theorem infinityToAffineLocalization_z (a : WeierstrassChart R) :
    infinityToAffineLocalization a (infinityZ a) = zYinv a := by
  change (MvPolynomial.aeval ![zX a * zYinv a, zYinv a])
    (MvPolynomial.X (1 : Fin 2)) = _
  simp

theorem infinityToAffineLocalization_z_isUnit (a : WeierstrassChart R) :
    IsUnit (infinityToAffineLocalization a (infinityZ a)) := by
  rw [infinityToAffineLocalization_z]
  apply IsUnit.of_mul_eq_one (zY a)
  rw [mul_comm, zY_mul_inv]

/-- `AlgHom` lift out of `Localization.Away x` along a map sending
`x` to a unit. -/
noncomputable def awayLiftAlgHom {A P : Type*} [CommRing A] [Algebra R A]
    [CommRing P] [Algebra R P] (x : A) (g : A →ₐ[R] P) (hg : IsUnit (g x)) :
    Localization.Away x →ₐ[R] P :=
  IsLocalization.liftAlgHom (M := Submonoid.powers x) (f := g) (fun y => by
    obtain ⟨n, hn⟩ := y.2
    rw [← hn, map_pow]
    exact hg.pow n)

theorem awayLiftAlgHom_algebraMap {A P : Type*} [CommRing A] [Algebra R A]
    [CommRing P] [Algebra R P] (x : A) (g : A →ₐ[R] P) (hg : IsUnit (g x))
    (r : A) :
    awayLiftAlgHom x g hg (algebraMap A (Localization.Away x) r) = g r :=
  IsLocalization.lift_eq _ _

/-- Extend the actual quotient map through the original Z-chart
localization via its universal property. -/
noncomputable def zOverlapToY (a : WeierstrassChart R) :
    zOverlap a →ₐ[R] yOverlap a :=
  awayLiftAlgHom (affineY a) (affineToInfinityLocalization a)
    (affineToInfinityLocalization_y_isUnit a)

/-- Extend the reverse quotient map through the original Y-chart
localization via its universal property. -/
noncomputable def yOverlapToZ (a : WeierstrassChart R) :
    yOverlap a →ₐ[R] zOverlap a :=
  awayLiftAlgHom (infinityZ a) (infinityToAffineLocalization a)
    (infinityToAffineLocalization_z_isUnit a)

/-- The maps carry original projective coordinate functions to the
correct fractions; no selected geometric line is involved. -/
@[simp] theorem zOverlapToY_x (a : WeierstrassChart R) :
    zOverlapToY a (zX a) = yX a * yZinv a := by
  exact (awayLiftAlgHom_algebraMap (affineY a) _
    (affineToInfinityLocalization_y_isUnit a) (affineX a)).trans
    (affineToInfinityLocalization_x a)

@[simp] theorem yOverlapToZ_x (a : WeierstrassChart R) :
    yOverlapToZ a (yX a) = zX a * zYinv a := by
  exact (awayLiftAlgHom_algebraMap (infinityZ a) _
    (infinityToAffineLocalization_z_isUnit a) (infinityX a)).trans
    (infinityToAffineLocalization_x a)

@[simp] theorem zOverlapToY_y (a : WeierstrassChart R) :
    zOverlapToY a (zY a) = yZinv a := by
  exact (awayLiftAlgHom_algebraMap (affineY a) _
    (affineToInfinityLocalization_y_isUnit a) (affineY a)).trans
    (affineToInfinityLocalization_y a)

@[simp] theorem yOverlapToZ_z (a : WeierstrassChart R) :
    yOverlapToZ a (yZ a) = zYinv a := by
  exact (awayLiftAlgHom_algebraMap (infinityZ a) _
    (infinityToAffineLocalization_z_isUnit a) (infinityZ a)).trans
    (infinityToAffineLocalization_z a)

end ArithCoh.Mumford.WeierstrassChart
