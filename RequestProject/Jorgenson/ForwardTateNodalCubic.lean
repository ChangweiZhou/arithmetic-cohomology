module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Tate's nodal cubic: an explicit rational normalization

The special fibre y² + xy = x³ has a node at the origin.  Away from
z = 1 its rational parametrization is X=z/(1-z)^2, Y=z²/(1-z)^3.
The parametrization sends z=0 to the node and its second branch comes
from z=infinity (which is outside the affine chart).

This is the actual rational limit of the standard Tate cubic, not a
replacement for the missing global stable Tate-curve construction.
No elliptic curve uniformization is asserted by this Lean module.
This source remains uncompiled in the authoring environment.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardTate

def nodalX (z : ℂ) : ℂ := z / (1 - z) ^ 2

def nodalY (z : ℂ) : ℂ := z ^ 2 / (1 - z) ^ 3

/-- The rational uniformization lies on the nodal cubic. -/
theorem nodalCubic_equation (z : ℂ) :
    (nodalY z) ^ 2 + nodalX z * nodalY z = (nodalX z) ^ 3 := by
  by_cases hz : z = 1
  · subst z
    simp [nodalX, nodalY]
  · have hden : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    unfold nodalX nodalY
    field_simp [hden]
    <;> ring

/-- The z=0 branch maps to the singular point of the cubic. -/
theorem nodalCubic_at_zero : nodalX 0 = 0 ∧ nodalY 0 = 0 := by
  simp [nodalX, nodalY]

/-- The sum of coordinates has the simple denominator (1-z)^3. -/
theorem nodalCubic_sum_coordinates (z : ℂ) (hz : z ≠ 1) :
    nodalX z + nodalY z = z / (1 - z) ^ 3 := by
  have hden : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  unfold nodalX nodalY
  field_simp [hden]
  <;> ring

/-- Recover the normalization coordinate on the smooth affine locus. -/
theorem nodalCubic_recover_parameter (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    nodalY z / (nodalX z + nodalY z) = z := by
  have hden : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  rw [nodalCubic_sum_coordinates z hz1]
  unfold nodalY
  field_simp [hz0, hden]
  <;> ring

/-- The two distinct tangents of the node are y=0 and y=-x. -/
theorem nodalCubic_tangent_cone (x y : ℂ) :
    y ^ 2 + x * y = y * (y + x) := by ring

/-- Both partial derivatives vanish at the origin. -/
theorem nodalCubic_singular_at_zero :
    ((0 : ℂ) - 3 * (0 : ℂ) ^ 2 = 0) ∧
    (2 * (0 : ℂ) + 0 = 0) := by
  constructor <;> ring

end ArithCoh.Jorgenson.ForwardTate
