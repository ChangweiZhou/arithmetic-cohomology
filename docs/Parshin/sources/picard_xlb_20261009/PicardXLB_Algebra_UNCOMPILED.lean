import Mathlib.Tactic

/-!
Picard XL-B: explicit polynomial identities in the normalization node chart.
WARNING: This is a Lean proof candidate, not a kernel-verified stage and it
has NOT been compiled in this environment. Scheme-level normalization,
properness, connected components and RH genera are not formalized here.
-/
set_option autoImplicit false

namespace ArithCoh.Parshin.PicardXLB

variable {R : Type*} [CommRing R]

def nodeUnit (q : R) : R := 1 - q ^ 2

/-- z*q-s^3 factors through the normalized-cover relation V^3=q(1-q^2). -/
theorem node_base_certificate (u v q : R) :
    (nodeUnit q * u ^ 3) * q - (u * v) ^ 3 =
      -u ^ 3 * (v ^ 3 - q * nodeUnit q) := by
  unfold nodeUnit
  ring

/-- y^3-z^2+s^6 vanishes on the normalized-cover chart. -/
theorem node_cover_certificate (u v q : R) :
    (nodeUnit q * u ^ 2) ^ 3 - (nodeUnit q * u ^ 3) ^ 2 +
      (u * v) ^ 6 =
      u ^ 6 * (v ^ 3 - q * nodeUnit q) *
        (v ^ 3 + q * nodeUnit q) := by
  unfold nodeUnit
  ring

theorem node_base_vanishes (u v q : R)
    (h : v ^ 3 = q * nodeUnit q) :
    (nodeUnit q * u ^ 3) * q = (u * v) ^ 3 := by
  apply sub_eq_zero.mp
  calc
    _ = -u ^ 3 * (v ^ 3 - q * nodeUnit q) := node_base_certificate u v q
    _ = 0 := by rw [h]; ring

theorem node_cover_vanishes (u v q : R)
    (h : v ^ 3 = q * nodeUnit q) :
    (nodeUnit q * u ^ 2) ^ 3 - (nodeUnit q * u ^ 3) ^ 2 +
      (u * v) ^ 6 = 0 := by
  rw [node_cover_certificate]
  rw [h]
  ring

theorem cusp_normalization (u : R) :
    (u ^ 2) ^ 3 = (u ^ 3) ^ 2 := by
  ring

end ArithCoh.Parshin.PicardXLB
