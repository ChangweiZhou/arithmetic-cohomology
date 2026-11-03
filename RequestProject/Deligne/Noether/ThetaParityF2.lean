import RequestProject.Deligne.Noether.ThetaRefinementF2

/-! # Faltings 1984, §6 (N07, finite part): even and odd theta characteristics

For a quadratic refinement `q` of the Weil form on `𝔽₂^{2g}` the Gauss sum
`Σ_u (-1)^{q(u)}` is `±2^g` (`gaussSum_refinement`); its sign is the Arf invariant
`thetaParity q`, and for `q = q_{[a;b]}` it equals `a·b` (`thetaParity_charForm`), the parity of
`θ[a;b]` on the Θ lane (`HalfChar.theta_neg`). Counting:
`2·#{even} = 2^g(2^g+1)`, `2·#{odd} = 2^g(2^g-1)` (`two_mul_card_even_char`,
`two_mul_card_odd_char`), and an even (odd) form has `2^{g-1}(2^g ± 1)` zeros
(`two_mul_card_zeros`). The proof is the product formula for the Gauss sum.
-/

set_option autoImplicit false
open scoped BigOperators

namespace ArithCoh.Deligne.Noether

/-- `(-1)^t` for `t ∈ 𝔽₂`. -/
def f2Sign (t : ZMod 2) : ℤ := if t = 0 then 1 else -1

theorem f2Sign_add (s t : ZMod 2) : f2Sign (s + t) = f2Sign s * f2Sign t := by
  fin_cases s <;> fin_cases t <;> decide

theorem f2Sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    f2Sign (∑ i ∈ s, f i) = ∏ i ∈ s, f2Sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [f2Sign]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, f2Sign_add, ih]

/-- The Gauss sum `Σ_u (-1)^{q(u)}`. -/
def gaussSum {g : ℕ} (q : F2Char g → ZMod 2) : ℤ := ∑ u, f2Sign (q u)

theorem one_coord_gauss (a b : ZMod 2) :
    ∑ p : ZMod 2 × ZMod 2, f2Sign (p.1 * p.2 + a * p.2 + b * p.1) = 2 * f2Sign (a * b) := by
  fin_cases a <;> fin_cases b <;> decide

theorem gaussSum_charForm {g : ℕ} (c : F2Char g) :
    gaussSum (charForm c) = 2 ^ g * f2Sign (f2Dot c.1 c.2) := by
  classical
  let e := Equiv.arrowProdEquivProdArrow (Fin g) (fun _ => ZMod 2) (fun _ => ZMod 2)
  have h1 : gaussSum (charForm c) =
      ∑ x : Fin g → ZMod 2 × ZMod 2, ∏ i, f2Sign ((x i).1 * (x i).2 + c.1 i * (x i).2 + c.2 i * (x i).1) := by
    unfold gaussSum
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [charForm, f2Sign_sum]
    rfl
  have h2 := Finset.sum_prod_piFinset (Finset.univ : Finset (ZMod 2 × ZMod 2))
    (fun i (p : ZMod 2 × ZMod 2) => f2Sign (p.1 * p.2 + c.1 i * p.2 + c.2 i * p.1))
  rw [Fintype.piFinset_univ] at h2
  rw [h1, h2]
  simp only [one_coord_gauss, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, f2Dot, f2Sign_sum]

theorem gaussSum_eq_zeros {g : ℕ} (q : F2Char g → ZMod 2) :
    gaussSum q = 2 * ((Finset.univ.filter fun u => q u = 0).card : ℤ) - 4 ^ g := by
  classical
  have hc : (Finset.univ : Finset (F2Char g)).card = 4 ^ g := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      ← mul_pow]
    norm_num
  have : gaussSum q = ∑ u : F2Char g, (2 * (if q u = 0 then (1 : ℤ) else 0) - 1) := by
    unfold gaussSum f2Sign
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> norm_num
  rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [hc]

/-- The Arf invariant (parity) of a form: `0` (even) iff the Gauss sum is positive. -/
def thetaParity {g : ℕ} (q : F2Char g → ZMod 2) : ZMod 2 := if 0 < gaussSum q then 0 else 1

theorem f2Sign_pos_iff (t : ZMod 2) : 0 < f2Sign t ↔ t = 0 := by
  unfold f2Sign; split_ifs with h <;> simp [h]

theorem thetaParity_charForm {g : ℕ} (c : F2Char g) :
    thetaParity (charForm c) = f2Dot c.1 c.2 := by
  unfold thetaParity
  rw [gaussSum_charForm]
  have hp : (0 : ℤ) < 2 ^ g := by positivity
  by_cases h : f2Dot c.1 c.2 = 0
  · rw [if_pos (mul_pos hp ((f2Sign_pos_iff _).2 h)), h]
  · have h1 : f2Dot c.1 c.2 = 1 := by
      generalize f2Dot c.1 c.2 = t at h ⊢; fin_cases t <;> simp_all
    rw [h1, if_neg]
    simp [f2Sign]

/-- **Arf = a·b.** The parity of a refinement is `a·b` for its characteristic `[a;b]`. -/
theorem thetaParity_eq_dot {g : ℕ} {q : F2Char g → ZMod 2} (hq : IsThetaRefinement q) :
    thetaParity q = f2Dot (charOfForm q).1 (charOfForm q).2 := by
  conv_lhs => rw [← charForm_charOfForm hq]
  exact thetaParity_charForm _

/-- Every refinement has Gauss sum `±2^g`. -/
theorem gaussSum_refinement {g : ℕ} {q : F2Char g → ZMod 2} (hq : IsThetaRefinement q) :
    gaussSum q = 2 ^ g * f2Sign (thetaParity q) := by
  rw [thetaParity_eq_dot hq]
  conv_lhs => rw [← charForm_charOfForm hq]
  exact gaussSum_charForm _

/-- An even (odd) refinement has `2^{g-1}(2^g+1)` (resp. `2^{g-1}(2^g-1)`) zeros. -/
theorem two_mul_card_zeros {g : ℕ} {q : F2Char g → ZMod 2} (hq : IsThetaRefinement q) :
    2 * ((Finset.univ.filter fun u => q u = 0).card : ℤ) =
      2 ^ g * (2 ^ g + f2Sign (thetaParity q)) := by
  have h := gaussSum_eq_zeros q
  rw [gaussSum_refinement hq] at h
  have : (4 : ℤ) ^ g = 2 ^ g * 2 ^ g := by rw [← mul_pow]; norm_num
  rw [mul_add, ← this]
  linarith

theorem charForm_zero_apply {g : ℕ} (u : F2Char g) : charForm 0 u = f2Dot u.1 u.2 := by
  simp [charForm, f2Dot]

/-- `2 · #{[a;b] : a·b = 0} = 2^g (2^g + 1)`. -/
theorem two_mul_card_even_char (g : ℕ) :
    2 * ((Finset.univ.filter fun c : F2Char g => f2Dot c.1 c.2 = 0).card : ℤ) =
      2 ^ g * (2 ^ g + 1) := by
  have h := two_mul_card_zeros (charForm_isThetaRefinement (0 : F2Char g))
  simp only [charForm_zero_apply, thetaParity_charForm] at h
  rw [h]
  simp [f2Dot, f2Sign]

/-- `2 · #{[a;b] : a·b = 1} = 2^g (2^g - 1)`. -/
theorem two_mul_card_odd_char (g : ℕ) :
    2 * ((Finset.univ.filter fun c : F2Char g => f2Dot c.1 c.2 = 1).card : ℤ) =
      2 ^ g * (2 ^ g - 1) := by
  classical
  have h := two_mul_card_even_char g
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (F2Char g))) (fun c : F2Char g => f2Dot c.1 c.2 = 0)
  have hne : (Finset.univ.filter fun c : F2Char g => ¬ f2Dot c.1 c.2 = 0) =
      Finset.univ.filter fun c : F2Char g => f2Dot c.1 c.2 = 1 := by
    apply Finset.filter_congr
    intro c _
    generalize f2Dot c.1 c.2 = t; fin_cases t <;> simp
  rw [hne, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ZMod.card] at hsplit
  have h4 : ((2 ^ g * 2 ^ g : ℕ) : ℤ) = 2 ^ g * 2 ^ g := by push_cast; ring
  have := congrArg (fun n : ℕ => (n : ℤ)) hsplit
  simp only [Nat.cast_add] at this
  rw [h4] at this
  linarith

end ArithCoh.Deligne.Noether
