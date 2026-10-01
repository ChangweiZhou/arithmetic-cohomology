module

public import Mathlib

/-!
# The degree of the explicit splitting field (Frey.06, field-degree part)

`K₀ = ℚ(i, √a, √b, √c)` has degree at most `16` over `ℚ`: it is the compositum of four fields
of degree at most `2`.
-/

@[expose] public section

noncomputable section

open IntermediateField Polynomial

namespace ArithCoh

/-- Adjoining a square root of a rational number gives degree at most `2`. -/
theorem finrank_adjoin_sqrt_le {L : Type*} [Field L] [Algebra ℚ L] (x : L) (c : ℚ)
    (h : x ^ 2 = algebraMap ℚ L c) : Module.finrank ℚ ℚ⟮x⟯ ≤ 2 := by
  have hm : (X ^ 2 - C c : ℚ[X]).Monic := by monicity!
  have hr : aeval x (X ^ 2 - C c : ℚ[X]) = 0 := by simp [h]
  have hint : IsIntegral ℚ x := ⟨_, hm, by simpa [aeval_def] using hr⟩
  rw [IntermediateField.adjoin.finrank hint]
  have := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ x hr) hm.ne_zero
  simpa [natDegree_X_pow_sub_C] using this

/-- **Frey.06 (field degree).** In any field `L ⊇ ℚ`, if `i² = -1`, `α² = a`, `β² = b`,
`γ² = c` with `a, b, c ∈ ℤ`, then `K₀ = ℚ(i, α, β, γ)` satisfies `[K₀ : ℚ] ≤ 16`. -/
theorem frey_field_degree {L : Type*} [Field L] [Algebra ℚ L] (i α β γ : L) (a b c : ℤ)
    (hi : i ^ 2 = -1) (ha : α ^ 2 = a) (hb : β ^ 2 = b) (hc : γ ^ 2 = c) :
    Module.finrank ℚ (adjoin ℚ ({i, α, β, γ} : Set L)) ≤ 16 := by
  rw [Set.insert_eq, Set.insert_eq, Set.insert_eq, adjoin_union, adjoin_union, adjoin_union]
  refine (finrank_sup_le _ _).trans ?_
  refine (Nat.mul_le_mul (finrank_adjoin_sqrt_le i (-1) (by simp [hi]))
    ((finrank_sup_le _ _).trans
    (Nat.mul_le_mul (finrank_adjoin_sqrt_le α a (by simp [ha]))
    ((finrank_sup_le _ _).trans
    (Nat.mul_le_mul (finrank_adjoin_sqrt_le β b (by simp [hb]))
      (finrank_adjoin_sqrt_le γ c (by simp [hc]))))))).trans ?_
  norm_num

/-- **Frey.06 (field degree), in `ℂ`.** `K₀ = ℚ(i, √a, √b, √c) ⊆ ℂ` (principal square roots)
satisfies `[K₀ : ℚ] ≤ 16`. -/
theorem frey_field_degree_complex (a b c : ℤ) :
    Module.finrank ℚ (adjoin ℚ ({Complex.I, (a : ℂ) ^ (2⁻¹ : ℂ), (b : ℂ) ^ (2⁻¹ : ℂ),
      (c : ℂ) ^ (2⁻¹ : ℂ)} : Set ℂ)) ≤ 16 :=
  frey_field_degree _ _ _ _ a b c Complex.I_sq (Complex.cpow_ofNat_inv_pow _ _)
    (Complex.cpow_ofNat_inv_pow _ _) (Complex.cpow_ofNat_inv_pow _ _)

end ArithCoh
