import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Faltings 1984, §6 (N07, finite part): theta characteristics over 𝔽₂

`F2Char g = (Fin g → ZMod 2) × (Fin g → ZMod 2)` is the carrier of half-integer characteristics
(the same carrier as `ArithCoh.Theta.HalfChar (Fin g)` on the Θ lane). It is also
`H¹(X, 𝔽₂) ≅ J[2]` with its standard symplectic (Weil) form `f2Symp`.

A **theta characteristic in the sense of Riemann–Mumford–Johnson** is a quadratic refinement
`q(u+v) = q u + q v + ω(u,v)` of the Weil form. Here we prove that the refinements are exactly
the forms `charForm c`, `c ∈ F2Char g` (`thetaRefinementEquiv`), so that there are exactly
`2^{2g}` of them (`card_thetaRefinement`): this is the fibre degree of `P → M_g` and `Q → A_g`.
-/

set_option autoImplicit false
open scoped BigOperators

namespace ArithCoh.Deligne.Noether

/-- Half-integer characteristics `[a;b]`, `a, b ∈ 𝔽₂^g`. -/
abbrev F2Char (g : ℕ) := (Fin g → ZMod 2) × (Fin g → ZMod 2)

/-- The standard symplectic (Weil) form on `𝔽₂^{2g}`. -/
def f2Symp {g : ℕ} (u v : F2Char g) : ZMod 2 :=
  ∑ i, (u.1 i * v.2 i + u.2 i * v.1 i)

/-- Quadratic refinements of the Weil form. -/
def IsThetaRefinement {g : ℕ} (q : F2Char g → ZMod 2) : Prop :=
  ∀ u v : F2Char g, q (u + v) = q u + q v + f2Symp u v

/-- `a·b`, whose value is the parity of `[a;b]`. -/
def f2Dot {g : ℕ} (a b : Fin g → ZMod 2) : ZMod 2 := ∑ i, a i * b i

/-- `q_{[a;b]}(x,x') = Σ xᵢx'ᵢ + aᵢx'ᵢ + bᵢxᵢ`. -/
def charForm {g : ℕ} (c : F2Char g) (u : F2Char g) : ZMod 2 :=
  ∑ i, (u.1 i * u.2 i + c.1 i * u.2 i + c.2 i * u.1 i)

theorem charForm_isThetaRefinement {g : ℕ} (c : F2Char g) :
    IsThetaRefinement (charForm c) := by
  intro u v
  simp only [charForm, f2Symp, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The characteristic of a form: `a_i = q(0,e_i)`, `b_i = q(e_i,0)`. -/
def charOfForm {g : ℕ} (q : F2Char g → ZMod 2) : F2Char g :=
  (fun i => q (0, Pi.single i 1), fun i => q (Pi.single i 1, 0))

theorem charForm_single_snd {g : ℕ} (c : F2Char g) (i : Fin g) :
    charForm c (0, Pi.single i 1) = c.1 i := by
  simp [charForm, Pi.single_apply]

theorem charForm_single_fst {g : ℕ} (c : F2Char g) (i : Fin g) :
    charForm c (Pi.single i 1, 0) = c.2 i := by
  simp [charForm, Pi.single_apply]

theorem charOfForm_charForm {g : ℕ} (c : F2Char g) : charOfForm (charForm c) = c := by
  ext i <;> simp [charOfForm, charForm_single_snd, charForm_single_fst]

/-- An additive function on `F2Char g` vanishing on the standard basis vanishes. -/
theorem additive_eq_zero_of_basis {g : ℕ} (d : F2Char g → ZMod 2)
    (hadd : ∀ u v, d (u + v) = d u + d v)
    (h1 : ∀ i, d (Pi.single i 1, 0) = 0) (h2 : ∀ i, d (0, Pi.single i 1) = 0) :
    ∀ u, d u = 0 := by
  let D : F2Char g →+ ZMod 2 := AddMonoidHom.mk' d hadd
  let L : F2Char g →ₗ[ZMod 2] ZMod 2 := D.toZModLinearMap 2
  have hL : L = 0 := by
    apply LinearMap.prod_ext
    · apply LinearMap.pi_ext
      intro i x
      have hx : (Pi.single i x : Fin g → ZMod 2) = x • Pi.single i 1 := by
        ext j; by_cases h : j = i <;> simp [h, Pi.single_apply]
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.zero_apply]
      rw [hx, show ((x • Pi.single i (1 : ZMod 2), (0 : Fin g → ZMod 2)) : F2Char g) =
        x • ((Pi.single i 1, 0) : F2Char g) by simp, L.map_smul]
      show x • d _ = 0
      rw [h1 i, smul_zero]
    · apply LinearMap.pi_ext
      intro i x
      have hx : (Pi.single i x : Fin g → ZMod 2) = x • Pi.single i 1 := by
        ext j; by_cases h : j = i <;> simp [h, Pi.single_apply]
      simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.zero_apply]
      rw [hx, show (((0 : Fin g → ZMod 2), x • Pi.single i (1 : ZMod 2)) : F2Char g) =
        x • ((0, Pi.single i 1) : F2Char g) by simp, L.map_smul]
      show x • d _ = 0
      rw [h2 i, smul_zero]
  intro u
  have := LinearMap.congr_fun hL u
  exact this

theorem charForm_charOfForm {g : ℕ} {q : F2Char g → ZMod 2} (hq : IsThetaRefinement q) :
    charForm (charOfForm q) = q := by
  funext u
  have hc := charForm_isThetaRefinement (charOfForm q)
  have h := additive_eq_zero_of_basis (fun u => q u - charForm (charOfForm q) u)
    (fun u v => by dsimp only; rw [hq u v, hc u v]; ring)
    (fun i => by simp only [charForm_single_fst, charOfForm]; ring)
    (fun i => by simp only [charForm_single_snd, charOfForm]; ring) u
  exact (sub_eq_zero.mp h).symm

/-- **Theta characteristics = quadratic refinements.** -/
def thetaRefinementEquiv (g : ℕ) : {q : F2Char g → ZMod 2 // IsThetaRefinement q} ≃ F2Char g where
  toFun q := charOfForm q.1
  invFun c := ⟨charForm c, charForm_isThetaRefinement c⟩
  left_inv q := Subtype.ext (charForm_charOfForm q.2)
  right_inv c := charOfForm_charForm c

theorem card_f2Char (g : ℕ) : Nat.card (F2Char g) = 2 ^ (2 * g) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  ring

/-- **N07 (count).** There are exactly `2^{2g}` quadratic refinements. -/
theorem card_thetaRefinement (g : ℕ) :
    Nat.card {q : F2Char g → ZMod 2 // IsThetaRefinement q} = 2 ^ (2 * g) := by
  rw [Nat.card_congr (thetaRefinementEquiv g), card_f2Char]

end ArithCoh.Deligne.Noether
