import RequestProject.Deligne.Noether.ThetaParityF2

/-! # Faltings 1984, §6 (N07, finite part): `2^{g-1}(2^g ± 1)` even/odd theta characteristics

`card_even_thetaRefinement`, `card_odd_thetaRefinement`: for `g = k+1`, the quadratic
refinements of the Weil form on `𝔽₂^{2g}` with Arf invariant 0 (resp. 1) number
`2^k(2^{k+1}+1)` (resp. `2^k(2^{k+1}-1)`). Also: any additive Weil-form-preserving `φ` maps
refinements to refinements, and bijections preserve parity.
-/

set_option autoImplicit false
open scoped BigOperators

namespace ArithCoh.Deligne.Noether

/-- Even refinements correspond to even characteristics under `thetaRefinementEquiv`. -/
def evenThetaRefinementEquiv (g : ℕ) :
    {q : F2Char g → ZMod 2 // IsThetaRefinement q ∧ thetaParity q = 0} ≃
      {c : F2Char g // f2Dot c.1 c.2 = 0} where
  toFun q := ⟨charOfForm q.1, by rw [← thetaParity_eq_dot q.2.1]; exact q.2.2⟩
  invFun c := ⟨charForm c.1, charForm_isThetaRefinement c.1, by rw [thetaParity_charForm]; exact c.2⟩
  left_inv q := Subtype.ext (charForm_charOfForm q.2.1)
  right_inv c := Subtype.ext (charOfForm_charForm c.1)

/-- Odd refinements correspond to odd characteristics. -/
def oddThetaRefinementEquiv (g : ℕ) :
    {q : F2Char g → ZMod 2 // IsThetaRefinement q ∧ thetaParity q = 1} ≃
      {c : F2Char g // f2Dot c.1 c.2 = 1} where
  toFun q := ⟨charOfForm q.1, by rw [← thetaParity_eq_dot q.2.1]; exact q.2.2⟩
  invFun c := ⟨charForm c.1, charForm_isThetaRefinement c.1, by rw [thetaParity_charForm]; exact c.2⟩
  left_inv q := Subtype.ext (charForm_charOfForm q.2.1)
  right_inv c := Subtype.ext (charOfForm_charForm c.1)

theorem nat_half_of_two_mul {n k : ℕ} {s : ℤ} (h : 2 * (n : ℤ) = 2 ^ (k + 1) * s)
    (m : ℕ) (hm : (m : ℤ) = s) : n = 2 ^ k * m := by
  have h2 : (2 : ℤ) * n = 2 * (2 ^ k * m) := by rw [h, hm, pow_succ]; ring
  have : (n : ℤ) = 2 ^ k * m := mul_left_cancel₀ (by norm_num) h2
  exact_mod_cast this

/-- **N07 (even count).** For `g = k+1 ≥ 1` there are `2^{g-1}(2^g+1)` even theta characteristics. -/
theorem card_even_thetaRefinement (k : ℕ) :
    Nat.card {q : F2Char (k + 1) → ZMod 2 // IsThetaRefinement q ∧ thetaParity q = 0} =
      2 ^ k * (2 ^ (k + 1) + 1) := by
  classical
  rw [Nat.card_congr (evenThetaRefinementEquiv (k + 1)), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  exact nat_half_of_two_mul (two_mul_card_even_char (k + 1)) _ (by push_cast; ring)

/-- **N07 (odd count).** For `g = k+1 ≥ 1` there are `2^{g-1}(2^g-1)` odd theta characteristics. -/
theorem card_odd_thetaRefinement (k : ℕ) :
    Nat.card {q : F2Char (k + 1) → ZMod 2 // IsThetaRefinement q ∧ thetaParity q = 1} =
      2 ^ k * (2 ^ (k + 1) - 1) := by
  classical
  rw [Nat.card_congr (oddThetaRefinementEquiv (k + 1)), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  exact nat_half_of_two_mul (two_mul_card_odd_char (k + 1)) _ (by push_cast [h1]; ring)

/-! ### The symplectic group permutes theta characteristics, preserving parity -/

/-- `q ∘ φ` is a refinement when `φ` is additive and preserves the Weil form. -/
theorem isThetaRefinement_comp {g : ℕ} {q : F2Char g → ZMod 2} (hq : IsThetaRefinement q)
    (φ : F2Char g → F2Char g) (hadd : ∀ u v, φ (u + v) = φ u + φ v)
    (hω : ∀ u v, f2Symp (φ u) (φ v) = f2Symp u v) : IsThetaRefinement (q ∘ φ) := by
  intro u v
  simp only [Function.comp_apply]
  rw [hadd, hq, hω]

/-- A bijective `φ` preserves the Gauss sum, hence the parity. -/
theorem thetaParity_comp_equiv {g : ℕ} (q : F2Char g → ZMod 2) (φ : F2Char g ≃ F2Char g) :
    thetaParity (q ∘ φ) = thetaParity q := by
  unfold thetaParity gaussSum
  rw [show (∑ u, f2Sign ((q ∘ φ) u)) = ∑ u, f2Sign (q u) from φ.sum_comp (fun u => f2Sign (q u))]

end ArithCoh.Deligne.Noether
