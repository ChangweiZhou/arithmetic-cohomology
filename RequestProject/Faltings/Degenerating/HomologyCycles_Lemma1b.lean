module

public import RequestProject.Faltings.Degenerating.HomologyCycles_Differentials
public import Mathlib.Tactic

/-!
# Homology and cycles — period matrix consequences (§4, lemmas 1b)

The principal part of `Y` from the asymptotic, and strict positivity of
the quadratic form for large `s_e` from the paper's lower bound.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace ArithCoh.Faltings.Degenerating.HomologyCycles

/-- The principal part: `Y - corr` is the explicit graph sum. -/
public theorem DiffData.Y_principal (D : DiffData)
    (k l : Fin D.r) :
    D.Y k l - D.corr k l =
      (∑ e : Fin D.nE, D.se e * D.rho k e * D.rho l e) / (2 * Real.pi) := by
  rw [D.Y_asymptotic]; ring

/-- For large node parameters the `Y` quadratic form is strictly
positive on nonzero vectors (from the paper's lower bound). -/
public theorem DiffData.Y_quad_pos (D : DiffData)
    {x : Fin D.r → ℝ} (hx : x ≠ 0) :
    ∃ S₀ : ℝ, 0 < S₀ ∧ ∀ hse : ∀ e : Fin D.nE, S₀ ≤ D.se e,
      0 < ∑ k, ∑ l, x k * D.Y k l * x l := by
  obtain ⟨c, hc, S₀, hS₀, hbound⟩ := D.Y_lower
  refine ⟨S₀, hS₀, fun hse => ?_⟩
  have h2 : 0 < ∑ k : Fin D.r, (x k) ^ 2 := by
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, x k₀ ≠ 0 := by
      by_contra h
      push_neg at h
      exact hx (funext h)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hk₀)
      (Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ k₀))
  have h1 := hbound hse x
  have h3 : 0 < c * ∑ k : Fin D.r, (x k) ^ 2 := mul_pos hc h2
  linarith

end ArithCoh.Faltings.Degenerating.HomologyCycles
