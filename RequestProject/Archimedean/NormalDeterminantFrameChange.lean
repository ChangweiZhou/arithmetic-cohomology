import RequestProject.RelativeCanonical.ExteriorFrameTransition

/-!
# Dual determinant coordinates of the original conormal frame

These algebraic identities supply the dual-frame part of the actual normal
determinant comparison. They use the original determinant coordinates over an
arbitrary commutative ring. The geometric comparison between pulled-back
conormal frames is separate and is not assumed here.

Source prepared against `RelativeCanonical.ExteriorFrameTransition` at
`03b36f2e8cb87677f89b0db236195dbfa1380832`; this file has not been compiled.
-/

noncomputable section

namespace ArithCoh.Archimedean.NormalDeterminantFrameChange

open ArithCoh.RelativeCanonical

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The inverse determinant coordinate sends one to the ordered basis wedge. -/
theorem determinantFrame_symm_one_eq_ιMulti {n : ℕ}
    (b : Module.Basis (Fin n) R M) :
    (determinantFrame b).symm 1 = exteriorPower.ιMulti R n b := by
  apply (determinantFrame b).injective
  simp only [LinearEquiv.apply_symm_apply, determinantFrame_ιMulti_self]

/-- Dual coordinates have the reversed change-of-basis determinant. -/
theorem dualDeterminantFrame_change_basis {n : ℕ}
    (b c : Module.Basis (Fin n) R M)
    (φ : Module.Dual R (⋀[R]^n M)) :
    dualDeterminantFrame b φ =
      (c.toMatrix b).det * dualDeterminantFrame c φ := by
  rw [dualDeterminantFrame_apply, determinantFrame_symm_one_eq_ιMulti]
  calc
    φ (exteriorPower.ιMulti R n b) =
        dualDeterminantFrame c φ *
          determinantFrame c (exteriorPower.ιMulti R n b) :=
      determinantFrame_evaluation c φ _
    _ = (c.toMatrix b).det * dualDeterminantFrame c φ := by
      rw [determinantFrame_change_basis c b, determinantFrame_ιMulti_self,
        mul_one, mul_comm]

/-- The normalized dual generator evaluates to one on its ordered basis wedge. -/
@[simp]
theorem dualDeterminantFrame_symm_one_apply_ιMulti {n : ℕ}
    (b : Module.Basis (Fin n) R M) :
    ((dualDeterminantFrame b).symm 1) (exteriorPower.ιMulti R n b) = 1 := by
  calc
    ((dualDeterminantFrame b).symm 1) (exteriorPower.ιMulti R n b) =
        dualDeterminantFrame b ((dualDeterminantFrame b).symm 1) *
          determinantFrame b (exteriorPower.ιMulti R n b) :=
      determinantFrame_evaluation b _ _
    _ = 1 := by
      rw [LinearEquiv.apply_symm_apply, determinantFrame_ιMulti_self, one_mul]

end ArithCoh.Archimedean.NormalDeterminantFrameChange
