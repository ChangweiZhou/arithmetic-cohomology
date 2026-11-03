module

public import RequestProject.Mumford.WeierstrassInfinityChart

/-!
# CP1: exact equation compatibility on the Z/Y overlap

The actual affine projective coordinate change on YZ != 0 is

  x_Z = x_Y / z_Y, y_Z = 1/z_Y.

To avoid introducing an arbitrary inverse ring or claiming the
unconstructed localization isomorphism, work in any commutative
R-algebra with elements x,z,w and the concrete condition z*w=1.
The exact original polynomial equations then satisfy

  z^3 F_Z(x*w,w) = G_Y(x,z).

This is a universal integral identity over every commutative ring
and works in all residue characteristics. It supplies the precise
equation preservation that the pending quotient-localization
coordinate map must use. No formal Mumford comparison is assumed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ArithCoh.Mumford.WeierstrassChart

variable {R : Type*} [CommRing R]

/-- The original Z-chart equation evaluated at actual coordinates. -/
theorem affineEquation_eval (a : WeierstrassChart R) (x y : R) :
    MvPolynomial.eval ![x, y] (affineEquation a) =
      x ^ 3 + a.a2 * x ^ 2 + a.a4 * x + a.a6 -
        y ^ 2 - a.a1 * x * y - a.a3 * y := by
  simp [affineEquation]
  ring

/-- The original Y-chart equation evaluated at actual coordinates. -/
theorem infinityEquation_eval (a : WeierstrassChart R) (x z : R) :
    MvPolynomial.eval ![x, z] (infinityEquation a) =
      x ^ 3 + a.a2 * x ^ 2 * z + a.a4 * x * z ^ 2 +
        a.a6 * z ^ 3 - z - a.a1 * x * z - a.a3 * z ^ 2 := by
  simp [infinityEquation]
  ring

/-- **Exact projective Z/Y overlap equation**, with denominator cleared.
The left-hand side is the original Z-chart polynomial evaluated at
(x_Y / z_Y, 1/z_Y); the right-hand side is the original Y-chart
polynomial. The equality is proved in the SAME base R without
passing through an unconstructed scheme or determinant identification. -/
theorem projective_overlap_equation (a : WeierstrassChart R)
    (x z w : R) (hzw : z * w = 1) :
    z ^ 3 * MvPolynomial.eval ![x * w, w] (affineEquation a) =
      MvPolynomial.eval ![x, z] (infinityEquation a) := by
  rw [affineEquation_eval, infinityEquation_eval]
  calc
    z ^ 3 * ((x * w) ^ 3 + a.a2 * (x * w) ^ 2 +
        a.a4 * (x * w) + a.a6 - w ^ 2 -
        a.a1 * (x * w) * w - a.a3 * w) =
      x ^ 3 * (z * w) ^ 3 +
        a.a2 * x ^ 2 * z * (z * w) ^ 2 +
        a.a4 * x * z ^ 2 * (z * w) +
        a.a6 * z ^ 3 - z * (z * w) ^ 2 -
        a.a1 * x * z * (z * w) ^ 2 -
        a.a3 * z ^ 2 * (z * w) := by ring
    _ = x ^ 3 + a.a2 * x ^ 2 * z + a.a4 * x * z ^ 2 +
          a.a6 * z ^ 3 - z - a.a1 * x * z - a.a3 * z ^ 2 := by
      rw [hzw]
      ring

end ArithCoh.Mumford.WeierstrassChart
