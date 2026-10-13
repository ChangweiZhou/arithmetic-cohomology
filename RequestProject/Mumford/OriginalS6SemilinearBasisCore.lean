module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Determinant

/-! Exact semilinear transport of the coordinates and determinant of an actual
basis. Extracted from the original reference determinant producer. -/

@[expose] public section
noncomputable section
namespace ArithCoh.Mumford.OriginalS6Divisor

section SemilinearBasisDeterminant

variable {F K V : Type*}
  [Field F] [Field K]
  [AddCommGroup V] [Module F V] [Module K V]
  {n : ℕ}

/- A genuine field-ring equivalence identifies the two scalar
actions on the SAME underlying original generic vector space. -/
variable (sigma : F ≃+* K)
  (hAction : ∀ (x : F) (z : V), sigma x • z = x • z)

/-- Exact normalized coordinate comparison of the original F-basis
with its ACTUAL coefficient-transported K-basis. -/
theorem semilinearBasis_repr_apply
    (b : Module.Basis (Fin n) F V) (z : V) (i : Fin n) :
    (b.mapCoeffs sigma hAction).repr z i =
      sigma (b.repr z i) := by
  rfl

/-- For EVERY tuple of original geometric sections, the determinant
under the changed coefficient field is the field-ring-equivalence
image of the old determinant. This is the semilinear piece of the
missing G1.8 local-to-original reference-basis calculation. -/
theorem semilinearBasis_det
    (b : Module.Basis (Fin n) F V) (z : Fin n → V) :
    (b.mapCoeffs sigma hAction).det z =
      sigma (b.det z) := by
  rw [Module.Basis.det_apply, Module.Basis.det_apply]
  have hm :
      (b.mapCoeffs sigma hAction).toMatrix z =
        (b.toMatrix z).map sigma := by
    ext i j
    simp only [Module.Basis.toMatrix_apply,
      Matrix.map_apply, semilinearBasis_repr_apply]
  rw [hm, RingEquiv.map_det, RingEquiv.mapMatrix_apply]

end SemilinearBasisDeterminant
end ArithCoh.Mumford.OriginalS6Divisor
