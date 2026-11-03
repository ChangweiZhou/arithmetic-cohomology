import Mathlib.Tactic

/-!
Exact algebraic certificates for the Picard XLC tangent derivation.

Source candidate adapted and compiled by the companion audit. These are intentionally only
universal commutative-ring identities. They do not construct a relative
canonical sheaf, a proper stable model, or a Hodge lattice.
-/
set_option autoImplicit false
namespace ArithCoh.Parshin.PicardXLC
variable {R : Type*} [CommRing R]

/-- E = C + 2 M is the logarithmic tangent Jacobian expression. -/
theorem tangent_z_cubic (z u C M E : R) (hE : E = C + 2*M) :
    (3*z*C)*C^2 + z*(2*C*(3*C*M)) - 3*u^2*(u*E) =
    3*E*(z*C^2-u^3) := by
  rw [hE]
  ring

theorem tangent_q_cubic (q v C M E : R) (hE : E = C + 2*M) :
    (-3*q*C) - 2*C*(3*C*M)*v^3 - C^2*(3*v^2*(-v*E)) =
    -3*C*(q-C^2*v^3) := by
  rw [hE]
  ring

theorem tangent_y_quadratic (y u C M E : R) (hE : E = C + 2*M) :
    (y*(2*C+M))*C + y*(3*C*M) - 2*u*(u*E) =
    2*E*(y*C-u^2) := by
  rw [hE]
  ring

theorem tangent_node (u v E : R) : (u*E)*v+u*(-v*E)=0 := by ring

theorem tangent_blowup (z q C : R) :
    (3*z*C)*q+z*(-3*q*C)=0 := by ring

theorem tangent_cover (y z C M : R) :
    3*y^2*(y*(2*C+M)) - 2*z*(3*z*C)*C - z^2*(3*C*M)=
    3*(2*C+M)*(y^3-z^2*C) := by ring

theorem tangent_C (z q C Cz Cq M : R) (hM : M = z*Cz-q*Cq) :
    3*z*C*Cz+(-3*q*C)*Cq=3*C*M := by
  rw [hM]
  ring

/-- The canonical candidate determinant has valuation 3n at a thickness-n node,
provided the geometric identification of n and the Hodge frame is proved. -/
theorem chi9_order (n : ℤ) : 2*(6*n)-9*n=3*n := by ring
end ArithCoh.Parshin.PicardXLC
