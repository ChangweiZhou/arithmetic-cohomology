module

public import RequestProject.Mumford.WeierstrassOverlapKaehler
public import RequestProject.Mumford.PlaneSmoothAdjunction

/-!
# CP1: comparison with the ORIGINAL smooth affine Hodge differential

On the actual Y-chart localization B_z, the original Z-chart
differential ω is transported by the explicitly constructed
affineToInfinityLocalization : A →ₐ[R] B_z and the genuine
KaehlerDifferential.map. This is NOT a freely chosen frame map.

Under formal smoothness of the ORIGINAL affine Z-chart A, this source
derives

  G_z * (transported ω) = du

as an equality in Ω[B_z/R], without dividing by either Jacobian
factor. The two independent differential relations Jω=dx and
Hω=dy, plus the actual Jacobian Bezout identity for the original
plane equation, determine the transported element uniquely.

This is exactly the normalization needed to identify the infinity
frame du/G_z after restricting to D(G_z). The final localization
comparison with the separately constructed infinityDerivativeOpen
and subsequent global proper-curve Hodge determinant remain further
geometric steps. No global Mumford theorem is claimed here.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open KaehlerDifferential
open ArithCoh.Mumford.PlaneSmoothResidue

namespace ArithCoh.Mumford.WeierstrassChart

variable {R : Type*} [CommRing R] (a : WeierstrassChart R)

private abbrev Y := yOverlap a
private abbrev A := affineRing a

/-- The Z-chart's original two Jacobian coefficients, EVALUATED through
the proven genuine overlap map, as elements of the actual B_z. -/
def overlapOldVertical : Y a :=
  2 * yZinv a +
    algebraMap R (Y a) a.a1 * (yX a * yZinv a) +
    algebraMap R (Y a) a.a3

def overlapOldHorizontal : Y a :=
  3 * (yX a * yZinv a) ^ 2 +
    2 * algebraMap R (Y a) a.a2 * (yX a * yZinv a) +
    algebraMap R (Y a) a.a4 -
    algebraMap R (Y a) a.a1 * yZinv a

/-- Explicit horizontal Jacobian of the ORIGINAL Y-chart equation,
evaluated into its localization from the actual polynomial partial. -/
theorem yGx_formula :
    yGx a =
      3 * yX a ^ 2 +
        2 * algebraMap R (Y a) a.a2 * yX a * yZ a +
        algebraMap R (Y a) a.a4 * yZ a ^ 2 -
        algebraMap R (Y a) a.a1 * yZ a := by
  unfold yGx
  change algebraMap (infinityAffineRing a) (Y a)
      (Ideal.Quotient.mk (Ideal.span {infinityEquation a})
        (MvPolynomial.pderiv (0 : Fin 2) (infinityEquation a))) = _
  rw [infinityEquation_pderiv_x]
  simp [yX, yZ, infinityX, infinityZ, coordinate,
    map_add, map_sub, map_mul, map_pow, map_ofNat,
    Ideal.Quotient.algebraMap_eq, IsScalarTower.algebraMap_apply]
  ring

theorem yJ_formula :
    yJ a = 2 +
      algebraMap R (Y a) a.a1 * yX a +
      algebraMap R (Y a) a.a3 * yZ a := by
  unfold yJ infinityJacobianFactor
  simp [yX, yZ, map_add, map_mul, map_ofNat,
    IsScalarTower.algebraMap_apply]

/-- The original vertical Jacobian transforms by exactly z⁻¹;
the relation z*z⁻¹=1 is from the genuine localization. -/
theorem overlapOldVertical_eq :
    overlapOldVertical a = yZinv a * yJ a := by
  rw [yJ_formula]
  have hz := yZ_mul_inv a
  calc
    overlapOldVertical a =
      yZinv a * (2 +
        algebraMap R (Y a) a.a1 * yX a +
        algebraMap R (Y a) a.a3 * yZ a) +
      algebraMap R (Y a) a.a3 * (1 - yZ a * yZinv a) := by
        unfold overlapOldVertical
        ring
    _ = yZinv a * (2 +
        algebraMap R (Y a) a.a1 * yX a +
        algebraMap R (Y a) a.a3 * yZ a) := by
        rw [hz, sub_self, mul_zero, add_zero]

/-- The original horizontal Jacobian transforms by exactly z⁻². -/
theorem overlapOldHorizontal_eq :
    overlapOldHorizontal a = (yZinv a) ^ 2 * yGx a := by
  rw [yGx_formula]
  have hz := yZ_mul_inv a
  calc
    overlapOldHorizontal a =
      (yZinv a) ^ 2 *
        (3 * yX a ^ 2 +
          2 * algebraMap R (Y a) a.a2 * yX a * yZ a +
          algebraMap R (Y a) a.a4 * yZ a ^ 2 -
          algebraMap R (Y a) a.a1 * yZ a) +
      (1 - yZ a * yZinv a) *
        (2 * algebraMap R (Y a) a.a2 * yX a * yZinv a +
          algebraMap R (Y a) a.a4 * (1 + yZ a * yZinv a) -
          algebraMap R (Y a) a.a1 * yZinv a) := by
        unfold overlapOldHorizontal
        ring
    _ = (yZinv a) ^ 2 *
        (3 * yX a ^ 2 +
          2 * algebraMap R (Y a) a.a2 * yX a * yZ a +
          algebraMap R (Y a) a.a4 * yZ a ^ 2 -
          algebraMap R (Y a) a.a1 * yZ a) := by
        rw [hz, sub_self, zero_mul, add_zero]

/-- One unit-free cancellation argument for two original Jacobian
relations. Used below with the actual Bezout coefficients, not a
hypothetical Mumford comparison or differential map. -/
private theorem cancel_by_two_jacobians
    {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    (j g q : S) (omega dx dy du : M)
    (hJ : j • omega = dx) (hG : g • omega = dy)
    (hDx : q • dx = j • du) (hDy : q • dy = g • du)
    (hBez : ∃ c d : S, c * j + d * g = 1) :
    q • omega = du := by
  let δ : M := q • omega - du
  have hj : j • δ = 0 := by
    change j • (q • omega - du) = 0
    calc
      j • (q • omega - du) = q • (j • omega) - j • du := by
        rw [smul_sub, smul_smul, smul_smul, mul_comm j q]
      _ = q • dx - j • du := by rw [hJ]
      _ = 0 := by rw [hDx, sub_self]
  have hg : g • δ = 0 := by
    change g • (q • omega - du) = 0
    calc
      g • (q • omega - du) = q • (g • omega) - g • du := by
        rw [smul_sub, smul_smul, smul_smul, mul_comm g q]
      _ = q • dy - g • du := by rw [hG]
      _ = 0 := by rw [hDy, sub_self]
  obtain ⟨c,d,hunit⟩ := hBez
  have hδ : δ = 0 := by
    calc
      δ = (1 : S) • δ := (one_smul _).symm
      _ = (c * j + d * g) • δ := by rw [hunit]
      _ = c • (j • δ) + d • (g • δ) := by
        rw [add_smul, mul_smul, mul_smul]
      _ = 0 := by rw [hj, hg, smul_zero, smul_zero, add_zero]
  exact sub_eq_zero.mp hδ

section SmoothAffine

variable [Algebra.FormallySmooth R (A a)]

/-- Give the actual B_z its A-algebra structure via the CONSTRUCTED
quotient map, not an unrelated or postulated algebra structure. -/
private noncomputable def affineOverlapAlgebra : Algebra (A a) (Y a) :=
  (affineToInfinityLocalization a).toRingHom.toAlgebra

local instance : Algebra (A a) (Y a) := affineOverlapAlgebra a
local instance : IsScalarTower R (A a) (Y a) :=
  IsScalarTower.of_algebraMap_eq'
    (affineToInfinityLocalization a).comp_algebraMap.symm

/-- Pull back the actual smooth affine curve's intrinsic, normalized
Weierstrass differential through the original geometric overlap map. -/
noncomputable def transportedWeierstrassDifferential : Ω[Y a⁄R] :=
  KaehlerDifferential.map R R (A a) (Y a)
    (smoothAffineWeierstrassDifferential a)

/-- The first original Jacobian identity survives actual differential
pullback: J_old*omega=d(x_Z), all in Ω[B_z/R]. -/
theorem transported_vertical :
    overlapOldVertical a • transportedWeierstrassDifferential a =
      dY a (yX a * yZinv a) := by
  have h := congrArg (KaehlerDifferential.map R R (A a) (Y a))
    (jacobian_smul_smoothAffineWeierstrassDifferential a)
  simpa [overlapOldVertical, transportedWeierstrassDifferential,
    affineToInfinityLocalization_x, affineToInfinityLocalization_y,
    affine_partial_y, KaehlerDifferential.map_D,
    IsScalarTower.algebraMap_apply, map_smul] using h

/-- The second original Jacobian identity also survives:
H_old*omega=d(y_Z). Its positive sign is the forced Weierstrass
residue orientation. -/
theorem transported_horizontal :
    overlapOldHorizontal a • transportedWeierstrassDifferential a =
      dY a (yZinv a) := by
  have h := congrArg (KaehlerDifferential.map R R (A a) (Y a))
    (horizontal_smul_smoothAffineWeierstrassDifferential a)
  simpa [overlapOldHorizontal, transportedWeierstrassDifferential,
    affineToInfinityLocalization_x, affineToInfinityLocalization_y,
    affine_partial_x, KaehlerDifferential.map_D,
    IsScalarTower.algebraMap_apply, map_smul] using h

/-- The two ORIGINAL partial derivatives generate the unit ideal by
the smooth-plane Jacobian Bezout theorem, after transporting them
through the actual overlap quotient map. -/
theorem transported_jacobian_bezout :
    ∃ c d : Y a,
      c * overlapOldVertical a + d * overlapOldHorizontal a = 1 := by
  obtain ⟨u,v,huv⟩ :=
    PlaneSmoothAdjunction.bezoutGradient R (affineEquation a)
      (affineEquation_regular a)
  have h := congrArg (affineToInfinityLocalization a) huv
  have hx :
      affineToInfinityLocalization a
        (partialCoordinate R (affineEquation a) 0) =
          overlapOldHorizontal a := by
    rw [affine_partial_x]
    simp [overlapOldHorizontal, affineToInfinityLocalization_x,
      affineToInfinityLocalization_y, IsScalarTower.algebraMap_apply]
    ring
  have hy :
      affineToInfinityLocalization a
        (partialCoordinate R (affineEquation a) 1) =
          -overlapOldVertical a := by
    rw [affine_partial_y]
    simp [overlapOldVertical, affineToInfinityLocalization_x,
      affineToInfinityLocalization_y, IsScalarTower.algebraMap_apply]
    ring
  simp only [map_add, map_mul, map_one, hx, hy] at h
  refine ⟨-(affineToInfinityLocalization a v),
    affineToInfinityLocalization a u, ?_⟩
  calc
    -(affineToInfinityLocalization a v) * overlapOldVertical a +
        affineToInfinityLocalization a u * overlapOldHorizontal a =
      affineToInfinityLocalization a u * overlapOldHorizontal a +
        affineToInfinityLocalization a v * (-overlapOldVertical a) := by ring
    _ = 1 := h

/-- CP1 affine-to-infinity normalized differential compatibility.

This is a statement about the SAME actual Kähler differential module
of the geometrically constructed overlap ring B_z:
  G_z * transported(ω_Z) = d(u).
It is derived, not posited, and it never divides by J, which can
vanish on a smooth curve. This pins the infinity-frame normalization
uniquely on D(G_z), pending the double-localization sheaf comparison. -/
theorem transported_differential_infinity_normalized :
    yGz a • transportedWeierstrassDifferential a =
      dY a (yX a) := by
  apply cancel_by_two_jacobians
    (overlapOldVertical a) (overlapOldHorizontal a) (yGz a)
    (transportedWeierstrassDifferential a)
    (dY a (yX a * yZinv a))
    (dY a (yZinv a))
    (dY a (yX a))
  · exact transported_vertical a
  · exact transported_horizontal a
  · rw [overlapOldVertical_eq]
    exact infinity_overlap_dx a
  · rw [overlapOldHorizontal_eq]
    exact infinity_overlap_dy a
  · exact transported_jacobian_bezout a

end SmoothAffine
end ArithCoh.Mumford.WeierstrassChart
