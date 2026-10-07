import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PrymFixedModelRealization

/-! The standard blow-up intersection identities are geometric inputs.
Their numerical consequences are derived in an actual bilinear pairing;
none of the final relative-canonical intersection numbers is an input.
These are algebraic surface intersections, not arithmetic degrees of a
specialized curve. -/

section Blowup
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def pencilFibreClass (k e : V) : V := (-2 : ℚ) • k - e
def blownUpCanonicalClass (k e : V) : V := k + e
def relativeCanonicalClass (k e : V) : V :=
  blownUpCanonicalClass k e + (2 : ℚ) • pencilFibreClass k e

theorem blowup_intersection_numbers (B : LinearMap.BilinForm ℚ V)
    (k e : V) (d b : ℚ)
    (hK : B k k = d) (hE : B e e = -b)
    (hKE : B k e = 0) (hEK : B e k = 0) :
    B (pencilFibreClass k e) (pencilFibreClass k e) = 4*d-b ∧
    B (blownUpCanonicalClass k e) (blownUpCanonicalClass k e) = d-b ∧
    B (blownUpCanonicalClass k e) (pencilFibreClass k e) = -2*d+b ∧
    B (relativeCanonicalClass k e) (relativeCanonicalClass k e) = 9*d-b := by
  simp only [pencilFibreClass, blownUpCanonicalClass, relativeCanonicalClass,
    map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hK, hE, hKE, hEK, mul_zero,
    zero_mul, sub_zero, add_zero, zero_add]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem frozen_blowup_intersection_numbers (B : LinearMap.BilinForm ℚ V)
    (k e : V) (hK : B k k = 2) (hE : B e e = -8)
    (hKE : B k e = 0) (hEK : B e k = 0) :
    B (pencilFibreClass k e) (pencilFibreClass k e) = 0 ∧
    B (blownUpCanonicalClass k e) (blownUpCanonicalClass k e) = -6 ∧
    B (blownUpCanonicalClass k e) (pencilFibreClass k e) = 4 ∧
    B (relativeCanonicalClass k e) (relativeCanonicalClass k e) = 10 := by
  have h := blowup_intersection_numbers B k e 2 8 hK hE hKE hEK
  norm_num at h
  exact h

end Blowup
end ArithCoh.Parshin.PrymFixedModelRealization
