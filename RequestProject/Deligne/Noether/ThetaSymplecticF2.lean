import RequestProject.Deligne.Noether.ThetaCountF2
import Mathlib.LinearAlgebra.SymplecticGroup

/-! # Faltings 1984, §6 (N07, finite part): `Sp(2g, 𝔽₂)` acts on theta characteristics

`F2Char g ≅ 𝔽₂^{g ⊕ g}` identifies the Weil form `f2Symp` with `uᵀ J v` for Mathlib's
`Matrix.J` (`f2Symp_eq_J`), so `Matrix.symplecticGroup (Fin g) (ZMod 2)` preserves it
(`f2Symp_matAct`) and acts on quadratic refinements by `q ↦ q ∘ A`, preserving parity
(`thetaRefinement_sp`). This is the monodromy action on the fibres of `P → M_g` and `Q → A_g`
(the level-2 reduction of `Sp(2g, ℤ)`), and the reason even/odd are the orbit invariants.
-/

set_option autoImplicit false
open scoped BigOperators
open Matrix

namespace ArithCoh.Deligne.Noether

/-- `F2Char g ≅ 𝔽₂^{g ⊕ g}`, the carrier of `Matrix.symplecticGroup (Fin g) (ZMod 2)`. -/
def f2CharVec (g : ℕ) : F2Char g ≃ (Fin g ⊕ Fin g → ZMod 2) :=
  (Equiv.sumArrowEquivProdArrow (Fin g) (Fin g) (ZMod 2)).symm

theorem f2Symp_eq_J {g : ℕ} (u v : F2Char g) :
    f2Symp u v = f2CharVec g u ⬝ᵥ (J (Fin g) (ZMod 2) *ᵥ f2CharVec g v) := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  simp only [f2Symp, J, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, f2CharVec,
    Sum.elim_inl, Sum.elim_inr, zero_mulVec, zero_add, add_zero, one_mulVec,
    Function.comp_def, Finset.sum_add_distrib, neg_mulVec, Pi.neg_apply,
    Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr,
    ZMod.neg_eq_self_mod_two]

/-- The action of a matrix on characteristics. -/
def f2MatAct {g : ℕ} (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod 2)) (u : F2Char g) :
    F2Char g :=
  (f2CharVec g).symm (A *ᵥ f2CharVec g u)

theorem f2MatAct_add {g : ℕ} (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod 2))
    (u v : F2Char g) : f2MatAct A (u + v) = f2MatAct A u + f2MatAct A v := by
  have hv : f2CharVec g (u + v) = f2CharVec g u + f2CharVec g v := by
    funext i; cases i <;> rfl
  have hs : ∀ x y : Fin g ⊕ Fin g → ZMod 2,
      (f2CharVec g).symm (x + y) = (f2CharVec g).symm x + (f2CharVec g).symm y := by
    intro x y; rfl
  simp only [f2MatAct, hv, mulVec_add, hs]

/-- Symplectic matrices preserve the Weil form. -/
theorem f2Symp_matAct {g : ℕ} {A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod 2)}
    (hA : A ∈ symplecticGroup (Fin g) (ZMod 2)) (u v : F2Char g) :
    f2Symp (f2MatAct A u) (f2MatAct A v) = f2Symp u v := by
  have hT : Aᵀ * J (Fin g) (ZMod 2) * A = J (Fin g) (ZMod 2) := by
    have := (SymplecticGroup.transpose_mem hA)
    rw [SymplecticGroup.mem_iff, transpose_transpose] at this
    exact this
  simp only [f2Symp_eq_J, f2MatAct, Equiv.apply_symm_apply]
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hT]

theorem f2MatAct_mul {g : ℕ} (A B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod 2))
    (u : F2Char g) : f2MatAct A (f2MatAct B u) = f2MatAct (A * B) u := by
  simp only [f2MatAct, Equiv.apply_symm_apply, mulVec_mulVec]

theorem f2MatAct_one {g : ℕ} (u : F2Char g) : f2MatAct 1 u = u := by
  simp only [f2MatAct, one_mulVec, Equiv.symm_apply_apply]

/-- `Sp(2g, 𝔽₂)` acting on `𝔽₂^{2g}`. -/
def f2SpEquiv {g : ℕ} (A : symplecticGroup (Fin g) (ZMod 2)) : F2Char g ≃ F2Char g where
  toFun := f2MatAct A.1
  invFun := f2MatAct (A⁻¹).1
  left_inv u := by
    rw [f2MatAct_mul, ← Submonoid.coe_mul, inv_mul_cancel]; exact f2MatAct_one u
  right_inv u := by
    rw [f2MatAct_mul, ← Submonoid.coe_mul, mul_inv_cancel]; exact f2MatAct_one u

/-- **`Sp(2g,𝔽₂)` permutes the theta characteristics and preserves their parity.** -/
theorem thetaRefinement_sp {g : ℕ} {q : F2Char g → ZMod 2} (hq : IsThetaRefinement q)
    (A : symplecticGroup (Fin g) (ZMod 2)) :
    IsThetaRefinement (q ∘ f2SpEquiv A) ∧ thetaParity (q ∘ f2SpEquiv A) = thetaParity q :=
  ⟨isThetaRefinement_comp hq _ (f2MatAct_add A.1) (f2Symp_matAct A.2),
    thetaParity_comp_equiv q (f2SpEquiv A)⟩

end ArithCoh.Deligne.Noether
