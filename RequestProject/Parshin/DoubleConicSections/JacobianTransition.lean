import RequestProject.Parshin.DoubleConicSections.JacobianCertificate
import Mathlib.Tactic

/-!
# Cross-multiplied transition of canonical differential frames.

The assertions are equalities in the ACTUAL two-step AdjoinRoot chart and
its ACTUAL modules of derivations. They require no coordinate denominators,
square roots, smoothness assumptions, or geometric sheaf input.

The later ring-localization/gluing theorem must construct the two chart
overlap maps and turn the identity here into a global omega/O(1) isomorphism.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.DoubleConicSections

variable {R : Type*} [CommRing R]

/-- An exact denominator-free multiplier identity in the actual affine ring.
It supplies the X/Z transition after both coordinate relations are imposed. -/
theorem chart_transition_multiplier_identity (a : R) :
    (2 * chartU a - 4 * algebraMap R (Chart R a) a * chartZ a ^ 3) *
        (chartZ a - 2 * chartY a ^ 2) -
      8 * algebraMap R (Chart R a) a * chartY a ^ 2 * chartZ a ^ 3 =
        -(2 * chartU a * chartZ a - 4 * algebraMap R (Chart R a) a) := by
  let b : Chart R a := algebraMap R (Chart R a) a
  let z : Chart R a := chartZ a
  let u : Chart R a := chartU a
  let y : Chart R a := chartY a
  have hrelY : z - y^2 - b*u = 0 := by
    dsimp [z, y, b, u]
    rw [chart_y_relation a]
    ring
  have hrelU : u^2 - 1 - z^4 = 0 := by
    dsimp [u, z]
    rw [chart_u_relation a]
    ring
  change (2*u-4*b*z^3)*(z-2*y^2)-8*b*y^2*z^3 = -(2*u*z-4*b)
  calc
    (2*u-4*b*z^3)*(z-2*y^2)-8*b*y^2*z^3 =
      -(2*u*z-4*b)+4*u*(z-y^2-b*u)+4*b*(u^2-1-z^4) := by ring
    _ = -(2*u*z-4*b) := by rw [hrelY, hrelU]; ring

variable (a : R)
variable {M : Type*} [AddCommGroup M] [Module (Chart R a) M]
  [Module R M] [IsScalarTower R (Chart R a) M]

/-- The cross-multiplied overlap relation for EVERY derivation into an actual
chart module. This is a universal Kähler-differential relation, not merely
an equality of symbolic numerator polynomials. -/
theorem chart_derivation_transition_cross (D : Derivation R (Chart R a) M) :
    (2 * chartU a - 4 * algebraMap R (Chart R a) a * chartZ a^3) •
        (chartZ a • D (chartY a) - chartY a • D (chartZ a)) =
      -(2 * chartU a * chartZ a - 4 * algebraMap R (Chart R a) a) •
        D (chartY a) := by
  let b : Chart R a := algebraMap R (Chart R a) a
  let z : Chart R a := chartZ a
  let u : Chart R a := chartU a
  let y : Chart R a := chartY a
  let t : Chart R a := 2*u - 4*b*z^3
  have hz : D z = (2*y) • D y + b • D u := by
    dsimp [z, y, b, u]
    exact (eq_sub_iff_add_eq.mp (derivation_y_relation a D)).symm
  have hdu : t • D u = (8*y*z^3) • D y := by
    dsimp [t, z, y, b, u]
    exact derivation_eliminated_relation a D
  have hc : t*(z-2*y^2)-8*b*y^2*z^3 = -(2*u*z-4*b) := by
    dsimp [t, z, y, b, u]
    exact chart_transition_multiplier_identity a
  change t • (z • D y - y • D z) = -(2*u*z-4*b) • D y
  calc
    t • (z • D y - y • D z) =
      (t*(z-2*y^2)) • D y - (b*y) • (t • D u) := by
        rw [hz]
        module
    _ = (t*(z-2*y^2)-8*b*y^2*z^3) • D y := by
        rw [hdu]
        module
    _ = -(2*u*z-4*b) • D y := by rw [hc]

end ArithCoh.Parshin.DoubleConicSections
