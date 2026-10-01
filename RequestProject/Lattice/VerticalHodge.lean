module

public import Mathlib

/-!
# The vertical graph formula in the directly proved Hodge-index sector (P.13, vertical part)

On a geometrically split reduced fibre with components `E_i`, the intersection numbers satisfy
`E_i · E_j = n_{ij} log Nv` for `i ≠ j` (`n_{ij}` the number of edges joining `i` and `j` in the
dual graph) and `F · E_i = 0` for the fibre `F = ∑ E_i`. For `V = ∑ c_i E_i`,
`V² = -∑_{\{i,j\}} n_{ij} (c_i - c_j)² log Nv ≤ 0`, loops contributing zero, with equality exactly
when `c` is constant on each connected fibre.
-/

@[expose] public section

noncomputable section

open Finset

namespace ArithCoh

variable {ι : Type*} [Fintype ι]

/-- For a symmetric matrix with zero row sums, `cᵀ M c = -½ ∑_{i,j} M_{ij} (c_i - c_j)²`. -/
lemma quadForm_eq_neg_half_sum (M : ι → ι → ℝ) (hsymm : ∀ i j, M i j = M j i)
    (hrow : ∀ i, ∑ j, M i j = 0) (c : ι → ℝ) :
    ∑ i, ∑ j, c i * c j * M i j = -(1 / 2) * ∑ i, ∑ j, M i j * (c i - c j) ^ 2 := by
  have h1 : ∑ i, ∑ j, M i j * c i ^ 2 = 0 := by
    simp_rw [← Finset.sum_mul, hrow, zero_mul, Finset.sum_const_zero]
  have h2 : ∑ i, ∑ j, M i j * c j ^ 2 = 0 := by
    rw [Finset.sum_comm]
    simp_rw [fun i j => hsymm j i, ← Finset.sum_mul, hrow, zero_mul, Finset.sum_const_zero]
  have hexp : ∀ i j, M i j * (c i - c j) ^ 2 =
      M i j * c i ^ 2 - 2 * (c i * c j * M i j) + M i j * c j ^ 2 := fun i j => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
  ring

/-- **P.13 (vertical graph formula).** If `E_i · E_j = n_{ij} ℓ` for `i ≠ j` (with `ℓ = log Nv`
and `n` symmetric) and every row of the intersection matrix sums to zero (`F · E_i = 0`), then
`V² = -½ ∑_{i,j} n_{ij} (c_i - c_j)² ℓ`, i.e. `-∑` over unordered edges; loops contribute `0`. -/
theorem vertical_self_intersection (M : ι → ι → ℝ) (n : ι → ι → ℕ) (ℓ : ℝ)
    (hn : ∀ i j, n i j = n j i) (hoff : ∀ i j, i ≠ j → M i j = n i j * ℓ)
    (hrow : ∀ i, ∑ j, M i j = 0) (c : ι → ℝ) :
    ∑ i, ∑ j, c i * c j * M i j = -(1 / 2) * ∑ i, ∑ j, (n i j : ℝ) * ℓ * (c i - c j) ^ 2 := by
  have hsymm : ∀ i j, M i j = M j i := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · rw [hoff i j hij, hoff j i (Ne.symm hij), hn]
  rw [quadForm_eq_neg_half_sum M hsymm hrow c]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · rw [hoff i j hij]

/-- **P.13 (sign and equality).** Under the same hypotheses with `ℓ > 0`, `V² ≤ 0`, and `V² = 0`
exactly when `c_i = c_j` for every pair of components joined by an edge. -/
theorem vertical_self_intersection_nonpos (M : ι → ι → ℝ) (n : ι → ι → ℕ) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hn : ∀ i j, n i j = n j i) (hoff : ∀ i j, i ≠ j → M i j = n i j * ℓ)
    (hrow : ∀ i, ∑ j, M i j = 0) (c : ι → ℝ) :
    ∑ i, ∑ j, c i * c j * M i j ≤ 0 ∧
      (∑ i, ∑ j, c i * c j * M i j = 0 ↔ ∀ i j, n i j ≠ 0 → c i = c j) := by
  rw [vertical_self_intersection M n ℓ hn hoff hrow c]
  have hterm : ∀ i j, 0 ≤ (n i j : ℝ) * ℓ * (c i - c j) ^ 2 := fun i j => by positivity
  have hsum : 0 ≤ ∑ i, ∑ j, (n i j : ℝ) * ℓ * (c i - c j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm i j
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h i j hij
    have h0 : ∑ i, ∑ j, (n i j : ℝ) * ℓ * (c i - c j) ^ 2 = 0 := by linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => hterm i j).1 h0 i (Finset.mem_univ _)
    have hij' := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm i j).1 hi j
      (Finset.mem_univ _)
    have hn0 : (0 : ℝ) < n i j := by exact_mod_cast Nat.pos_of_ne_zero hij
    have : (c i - c j) ^ 2 = 0 := by
      rcases mul_eq_zero.1 hij' with h | h
      · exact absurd h (by positivity)
      · exact h
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  · intro h
    have : ∀ i j, (n i j : ℝ) * ℓ * (c i - c j) ^ 2 = 0 := by
      intro i j
      by_cases hij : n i j = 0
      · simp [hij]
      · rw [h i j hij]; ring
    simp [this]

/-- **P.13 (equality on a connected fibre).** If moreover the dual graph is connected, `V² = 0`
exactly when the coefficients `c_i` are all equal, i.e. `V` is a multiple of the fibre. -/
theorem vertical_self_intersection_eq_zero_iff (M : ι → ι → ℝ) (n : ι → ι → ℕ) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hn : ∀ i j, n i j = n j i) (hoff : ∀ i j, i ≠ j → M i j = n i j * ℓ)
    (hrow : ∀ i, ∑ j, M i j = 0)
    (hconn : ∀ i j, Relation.EqvGen (fun x y => n x y ≠ 0) i j) (c : ι → ℝ) :
    ∑ i, ∑ j, c i * c j * M i j = 0 ↔ ∀ i j, c i = c j := by
  rw [(vertical_self_intersection_nonpos M n hℓ hn hoff hrow c).2]
  constructor
  · intro h i j
    induction hconn i j with
    | rel x y hxy => exact h x y hxy
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h i j _
    exact h i j

end ArithCoh
