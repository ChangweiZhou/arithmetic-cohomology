module

public import RequestProject.Archimedean.WentworthHaarPairingDeterminantMajorant
public import Mathlib.LinearAlgebra.Matrix.Block

set_option autoImplicit false

/-!
# Actual finite Haar determinant and its principal pairing determinants

UNCOMPILED CANDIDATE. Row multilinearity and the literal identity rows identify
the finite identity-plus-pairing determinant with its principal-minor expansion.
This is a finite matrix attachment for the same original Haar vectors used in
the convergent presentation series; no infinite determinant identity is assumed.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPlumbingSeam
open ArithCoh.Archimedean.WentworthCircle

private theorem det_mixed_identity_rows
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (s : Finset ι) :
    Matrix.det (s.piecewise M (1 : Matrix ι ι ℂ)) =
      Matrix.det (fun i j : s => M i.val j.val) := by
  classical
  let B : Matrix ι ι ℂ := s.piecewise M (1 : Matrix ι ι ℂ)
  have hzero : ∀ i, i ∉ s → ∀ j, j ∈ s → B i j = 0 := by
    intro i hi j hj
    have hij : i ≠ j := by
      intro he
      subst j
      exact hi hj
    simp [B, Finset.piecewise, hi, Matrix.one_apply, hij]
  have hinside : Matrix.toSquareBlockProp B (fun i => i ∈ s) =
      (fun i j : s => M i.val j.val) := by
    ext i j
    change B i.val j.val = M i.val j.val
    simp [B, Finset.piecewise, i.property]
  have houtside : Matrix.toSquareBlockProp B (fun i => i ∉ s) = 1 := by
    ext i j
    change B i.val j.val = (if i = j then (1 : ℂ) else 0)
    by_cases hij : i = j
    · subst j
      simp [B, Finset.piecewise, i.property]
    · have hv : i.val ≠ j.val := fun he => hij (Subtype.ext he)
      simp [B, Finset.piecewise, i.property, Matrix.one_apply, hij, hv]
  have hd := Matrix.twoBlockTriangular_det B (fun i => i ∈ s) hzero
  rw [hinside, houtside, Matrix.det_one, mul_one] at hd
  have hFintype : Subtype.fintype (fun i : ι => i ∈ s) =
      Finset.Subtype.fintype s := Subsingleton.elim _ _
  have hdet := congrArg
    (fun ft : Fintype s =>
      @Matrix.det s (inferInstance : DecidableEq s) ft ℂ inferInstance
        (fun i j : s => M i.val j.val)) hFintype
  exact hd.trans hdet

/-- The literal finite identity-plus-rank-one pairing matrix is exactly the
sum of its principal pairing determinants on the same original Haar vectors. -/
theorem haar_finite_det_identity_add_expansion
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → H) :
    Matrix.det (fun i j => (if i = j then (1 : ℂ) else 0) + inner ℂ (v i) (u j)) =
      ∑ s : Finset ι, Matrix.det (fun i j : s => inner ℂ (v i.val) (u j.val)) := by
  classical
  let M : Matrix ι ι ℂ := fun i j => inner ℂ (v i) (u j)
  have hadd : Matrix.det (M + 1) =
      ∑ s : Finset ι, Matrix.det (s.piecewise M (1 : Matrix ι ι ℂ)) :=
    (Matrix.detRowAlternating : (ι → ℂ) [⋀^ι]→ₗ[ℂ] ℂ).toMultilinearMap.map_add_univ M (1 : Matrix ι ι ℂ)
  change Matrix.det (1 + M) = _
  rw [add_comm, hadd]
  apply Finset.sum_congr rfl
  intro s hs
  exact det_mixed_identity_rows M s

/-- A quantitative bound on the nonconstant part of the actual finite matrix
determinant in terms of the original individual rank-one masses. -/
theorem haar_finite_det_sub_one_norm_le_principal_mass
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → H) :
    ‖Matrix.det (fun i j => (if i = j then (1 : ℂ) else 0) +
        inner ℂ (v i) (u j)) - 1‖ ≤
      ∑ s ∈ (Finset.univ.erase (∅ : Finset ι)),
        ((Fintype.card s).factorial : ℝ) * ∏ i : s, (‖v i.val‖ * ‖u i.val‖) := by
  classical
  let f : Finset ι → ℂ := fun s =>
    Matrix.det (fun i j : s => inner ℂ (v i.val) (u j.val))
  have hf : f ∅ = 1 := by
    simp [f, Matrix.det_isEmpty]
  rw [haar_finite_det_identity_add_expansion]
  change ‖(∑ s : Finset ι, f s) - 1‖ ≤ _
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ (∅ : Finset ι)), hf,
    add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro s hs
  exact haar_pairing_det_norm_le_factorial_mass
    (fun i : s => u i.val) (fun i : s => v i.val)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
