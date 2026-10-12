module

public import RequestProject.Mumford.WeierstrassOverlapLocalHom

/-!
# CP1: the genuine Z/Y overlap algebra isomorphism

The previous module constructs BOTH concrete maps out of the ORIGINAL
localized Weierstrass coordinate rings. Here we prove they are inverse,
first on the original quotient-ring generators and then on all
localized elements using the uniqueness theorem for IsLocalization.

No chart equivalence, generic Mumford scalar or Picard identity is an
input. This supplies the actual geometric overlap needed for the
proper-curve Weierstrass differential.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ArithCoh.Mumford.WeierstrassChart

variable {R : Type*} [CommRing R] (a : WeierstrassChart R)

/-- A map out of the localization takes the actual inverse of the
localizing element to the inverse of its specified image. -/
theorem yOverlapToZ_zinverse :
    yOverlapToZ a (yZinv a) = zY a := by
  have h :
      zYinv a * yOverlapToZ a (yZinv a) = 1 := by
    calc
      zYinv a * yOverlapToZ a (yZinv a) =
          yOverlapToZ a (yZ a) * yOverlapToZ a (yZinv a) := by
            rw [yOverlapToZ_z]
      _ = yOverlapToZ a (yZ a * yZinv a) := by rw [map_mul]
      _ = 1 := by rw [yZ_mul_inv, map_one]
  calc
    yOverlapToZ a (yZinv a) =
        (zY a * zYinv a) * yOverlapToZ a (yZinv a) := by
          rw [zY_mul_inv, one_mul]
    _ = zY a * (zYinv a * yOverlapToZ a (yZinv a)) := by ring
    _ = zY a := by rw [h, mul_one]

theorem zOverlapToY_yinverse :
    zOverlapToY a (zYinv a) = yZ a := by
  have h :
      yZinv a * zOverlapToY a (zYinv a) = 1 := by
    calc
      yZinv a * zOverlapToY a (zYinv a) =
          zOverlapToY a (zY a) * zOverlapToY a (zYinv a) := by
            rw [zOverlapToY_y]
      _ = zOverlapToY a (zY a * zYinv a) := by rw [map_mul]
      _ = 1 := by rw [zY_mul_inv, map_one]
  calc
    zOverlapToY a (zYinv a) =
        (yZ a * yZinv a) * zOverlapToY a (zYinv a) := by
          rw [yZ_mul_inv, one_mul]
    _ = yZ a * (yZinv a * zOverlapToY a (zYinv a)) := by ring
    _ = yZ a := by rw [h, mul_one]

/-- Checking the composite on the original x of the Z-chart. -/
theorem yOverlapToZ_zOverlapToY_x :
    yOverlapToZ a (zOverlapToY a (zX a)) = zX a := by
  rw [zOverlapToY_x, map_mul, yOverlapToZ_x, yOverlapToZ_zinverse]
  calc
    (zX a * zYinv a) * zY a =
        zX a * (zYinv a * zY a) := by ring
    _ = zX a := by rw [mul_comm (zYinv a), zY_mul_inv, mul_one]

theorem yOverlapToZ_zOverlapToY_y :
    yOverlapToZ a (zOverlapToY a (zY a)) = zY a := by
  rw [zOverlapToY_y, yOverlapToZ_zinverse]

/-- Checking the reverse composite on the original u of the Y-chart. -/
theorem zOverlapToY_yOverlapToZ_x :
    zOverlapToY a (yOverlapToZ a (yX a)) = yX a := by
  rw [yOverlapToZ_x, map_mul, zOverlapToY_x, zOverlapToY_yinverse]
  calc
    (yX a * yZinv a) * yZ a =
        yX a * (yZinv a * yZ a) := by ring
    _ = yX a := by rw [mul_comm (yZinv a), yZ_mul_inv, mul_one]

theorem zOverlapToY_yOverlapToZ_z :
    zOverlapToY a (yOverlapToZ a (yZ a)) = yZ a := by
  rw [yOverlapToZ_z, zOverlapToY_yinverse]

/-- Equality of algebra homomorphisms on the original Z-chart is
checked on the TWO ACTUAL quotient-coordinate generators. -/
theorem yOverlapToZ_comp_zOverlapToY :
    (yOverlapToZ a).comp (zOverlapToY a) = AlgHom.id R (zOverlap a) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (affineY a))
  apply Ideal.Quotient.algHom_ext R
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simpa only [AlgHom.comp_apply, Algebra.algHom_apply, AlgHom.id_apply,
      affineX, zX, coordinate] using (yOverlapToZ_zOverlapToY_x a)
  · simpa only [AlgHom.comp_apply, Algebra.algHom_apply, AlgHom.id_apply,
      affineY, zY, coordinate] using (yOverlapToZ_zOverlapToY_y a)

/-- The reverse equality, again verified on the genuine quotient
coordinates and then extended uniquely through localization. -/
theorem zOverlapToY_comp_yOverlapToZ :
    (zOverlapToY a).comp (yOverlapToZ a) = AlgHom.id R (yOverlap a) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (infinityZ a))
  apply Ideal.Quotient.algHom_ext R
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simpa only [AlgHom.comp_apply, Algebra.algHom_apply, AlgHom.id_apply,
      infinityX, yX, coordinate] using (zOverlapToY_yOverlapToZ_x a)
  · simpa only [AlgHom.comp_apply, Algebra.algHom_apply, AlgHom.id_apply,
      infinityZ, yZ, coordinate] using (zOverlapToY_yOverlapToZ_z a)

/-- A REAL R-algebra equivalence of the localizations of the original
Weierstrass coordinate rings. Every map and inverse is constructed
from the defining equations and the localization universal property. -/
noncomputable def actualWeierstrassOverlap :
    zOverlap a ≃ₐ[R] yOverlap a :=
  AlgEquiv.ofAlgHom (zOverlapToY a) (yOverlapToZ a)
    (zOverlapToY_comp_yOverlapToZ a)
    (yOverlapToZ_comp_zOverlapToY a)

@[simp] theorem actualWeierstrassOverlap_x :
    actualWeierstrassOverlap a (zX a) = yX a * yZinv a :=
  zOverlapToY_x a

@[simp] theorem actualWeierstrassOverlap_y :
    actualWeierstrassOverlap a (zY a) = yZinv a :=
  zOverlapToY_y a

@[simp] theorem actualWeierstrassOverlap_symm_x :
    (actualWeierstrassOverlap a).symm (yX a) = zX a * zYinv a :=
  yOverlapToZ_x a

@[simp] theorem actualWeierstrassOverlap_symm_z :
    (actualWeierstrassOverlap a).symm (yZ a) = zYinv a :=
  yOverlapToZ_z a

end ArithCoh.Mumford.WeierstrassChart
