module

/-
  HodgeIndex_Lemma1.lean — radical of the fibre pairing (Thm 4a, p.408).

  The paper: the square is "zero only if all b_j are equal (since F_v is
  connected)". Formalized: vanishing of the quadratic form forces b constant
  along each connected component of the dual graph; with F_v connected, b is
  globally constant — i.e. the radical is the line spanned by the fibre
  F_v = Σ a_j C_j (the constant coefficient vector).
-/

public import RequestProject.Faltings.Calculus.HodgeIndex_Lemma1

namespace FaltingsCalculus

open Finset

variable {r : ℕ} (F : FibrePairing r)

/-- Vanishing forces equality of coefficients across an intersecting pair. -/
public theorem adj_eq_of_quadForm_eq_zero {b : Fin r → ℝ}
    (hQ : quadForm F.M b = 0) {j k : Fin r}
    (hjk : j ≠ k) (hadj : F.M j k ≠ 0) : b j = b k := by
  have hS : ∑ j', ∑ k', (b j' - b k') ^ 2 * F.M j' k' = 0 := by
    have h := quadForm_eq_neg_half F b
    rw [hQ] at h
    linarith
  have term_nn : ∀ x ∈ (Finset.univ : Finset (Fin r)),
      ∀ y ∈ (Finset.univ : Finset (Fin r)),
        0 ≤ (b x - b y) ^ 2 * F.M x y :=
    fun x _ y _ => diffTerm_nonneg F b x y
  have outer_nn : ∀ j' ∈ (Finset.univ : Finset (Fin r)),
      0 ≤ ∑ k', (b j' - b k') ^ 2 * F.M j' k' :=
    fun j' _ => Finset.sum_nonneg (fun k' _ => diffTerm_nonneg F b j' k')
  have h_outer := (Finset.sum_eq_zero_iff_of_nonneg outer_nn).mp hS
  have h_inner := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k' _ => diffTerm_nonneg F b j k')).mp (h_outer j (Finset.mem_univ j))
  have hterm := h_inner k (Finset.mem_univ k)
  have hsq : (b j - b k) ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_right hadj
  have hsub : b j - b k = 0 := (pow_eq_zero_iff two_ne_zero).mp hsq
  exact sub_eq_zero.mp hsub

end FaltingsCalculus
