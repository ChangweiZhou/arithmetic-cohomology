module

public import Mathlib.Algebra.Module.Equiv.Defs

/-! A small generic identity-composition lemma. Keeping the middle equivalence
abstract prevents geometric consumers from reducing its construction merely
to remove identity comparisons on its two sides. -/

@[expose] public section
namespace ArithCoh.SerreLambda
variable {R A B : Type*} [Semiring R]
  [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]

theorem linearEquivSandwich_eq_of_refl (e : A ≃ₗ[R] B)
    (u : A ≃ₗ[R] A) (v : B ≃ₗ[R] B)
    (hu : u = LinearEquiv.refl R A) (hv : v = LinearEquiv.refl R B) :
    (u.trans e).trans v = e := by
  rw [hu, hv, LinearEquiv.refl_trans, LinearEquiv.trans_refl]

end ArithCoh.SerreLambda
