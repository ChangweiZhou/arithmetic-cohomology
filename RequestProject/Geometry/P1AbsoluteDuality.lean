module

public import RequestProject.Geometry.P1Residue
public import RequestProject.Arith.Codifferent

/-!
# Absolute (codifferent) duality on `ℙ¹_R` (G7)

Let `R` be a commutative ring and `Dinv = Dinv ℤ R = Hom_ℤ(R, ℤ)` the canonical inverse-different
module of Round 1 (`RequestProject/Arith/Codifferent.lean`).  Combining

* **G6** (`serreDualityH1`, with coefficients `M = Dinv`):
  `H¹(O(-n-2) ⊗ Dinv) ≃ₗ[R] Hom_R(H⁰(O(n)), Dinv)`, and
* **AC1** (`codifferentDualEquiv`, the actual Round-1 equivalence, no second trace-dual):
  `Hom_R(H⁰(O(n)), Hom_ℤ(R, ℤ)) ≃ₗ[ℤ] Hom_ℤ(H⁰(O(n)), ℤ)`,

we obtain **(G7)** `absoluteSerreDuality : H¹(O(-n-2) ⊗ Dinv) ≃ₗ[ℤ] Hom_ℤ(H⁰(O(n)), ℤ)`, explicitly
`[η] ↦ (s ↦ Res(s η dx)(1))` (`absoluteSerreDuality_mk`).  The inverse different enters exactly
once, as the coefficient module of the Čech complex.

We also prove the base-change identification `H¹(O(m)) ⊗_R M ≃ H¹(O(m) ⊗ M)`
(`h1TensorEquiv`), so G7 can equally be read as `H¹(O(-n-2)) ⊗_R Dinv ≃ Hom_ℤ(H⁰(O(n)), ℤ)`
(`absoluteSerreDuality_tensor`).
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace ArithCoh.P1Cech

open ArithCoh.P1

variable (R : Type*) [CommRing R]

/-- **(G7) Absolute Serre duality on `ℙ¹_R` through the codifferent.**  For every integer `n`,

  `H¹(ℙ¹_R, O(-n-2) ⊗ Dinv) ≃ₗ[ℤ] Hom_ℤ(H⁰(ℙ¹_R, O(n)), ℤ)`,

the composite of relative duality (G6, coefficients `Dinv`) and Round-1 AC1
(`codifferentDual_equiv_zDual = codifferentDualEquiv`). -/
def absoluteSerreDuality (n : ℤ) : H1 R (Dinv ℤ R) (-n - 2) ≃ₗ[ℤ] (H0 R R n →ₗ[ℤ] ℤ) :=
  ((serreDualityH1 R (Dinv ℤ R) n).restrictScalars ℤ).trans
    (codifferentDual_equiv_zDual R (H0 R R n))

/-- Explicit form of G7: `[η] ↦ (s ↦ Res_{x=0}(f η dx)(1))`, where `Res(f η dx) ∈ Dinv`. -/
theorem absoluteSerreDuality_mk (n : ℤ) (η : C1 (Dinv ℤ R)) (s : H0 R R n) :
    absoluteSerreDuality R n (Submodule.Quotient.mk η) s = resPairC R (Dinv ℤ R) (s : C0 R).1 η 1 :=
  rfl

/-- The route of G7 goes through the actual Round-1 equivalence `codifferentDualEquiv`. -/
theorem absoluteSerreDuality_eq (n : ℤ) (η : H1 R (Dinv ℤ R) (-n - 2)) :
    absoluteSerreDuality R n η = codifferentDualEquiv (serreDualityH1 R (Dinv ℤ R) n η) :=
  rfl

variable {R}

section Tensor

variable (M : Type*) [AddCommGroup M] [Module R M]

/-- **Base change for Čech `H¹`**: `H¹(O(m)) ⊗_R M ≃ₗ[R] H¹(O(m) ⊗ M)`, through the coefficient
coordinates `H¹(O(m)) ≃ R^{(-m-1)₊}` and `H¹(O(m) ⊗ M) ≃ M^{(-m-1)₊}`. -/
def h1TensorEquiv (m : ℤ) : H1 R R m ⊗[R] M ≃ₗ[R] H1 R M m :=
  (TensorProduct.congr (h1Equiv R R m) (LinearEquiv.refl R M)).trans
    ((TensorProduct.comm R _ M).trans
      ((TensorProduct.piScalarRight R R M (Fin (h1rank m))).trans (h1Equiv R M m).symm))

/-- On basis vectors: `[x^{-1-i}] ⊗ m ↦ [m x^{-1-i}]`. -/
theorem h1TensorEquiv_basis (m : ℤ) (i : Fin (h1rank m)) (x : M) :
    h1TensorEquiv M m (h1Basis R m i ⊗ₜ x) =
      Submodule.Quotient.mk (Finsupp.single (-1 - ((i : ℕ) : ℤ)) x) := by
  classical
  have hb : h1Equiv R R m (h1Basis R m i) = Pi.single i 1 := by
    rw [h1Basis, Module.Basis.coe_ofEquivFun]
    exact LinearEquiv.apply_symm_apply _ _
  have hx : (fun j => (Pi.single i (1 : R) : Fin (h1rank m) → R) j • x) = Pi.single i x := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  simp only [h1TensorEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, TensorProduct.comm_tmul, hb, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul, hx]
  rw [h1Equiv_symm_apply, h1LiftC_apply,
    sum_single_pi_single (fun j : Fin (h1rank m) => -1 - ((j : ℕ) : ℤ))]

end Tensor

variable (R)

/-- **(G7, tensor form)** `H¹(ℙ¹_R, O(-n-2)) ⊗_R Dinv ≃ₗ[ℤ] Hom_ℤ(H⁰(ℙ¹_R, O(n)), ℤ)`. -/
def absoluteSerreDuality_tensor (n : ℤ) :
    H1 R R (-n - 2) ⊗[R] Dinv ℤ R ≃ₗ[ℤ] (H0 R R n →ₗ[ℤ] ℤ) :=
  ((h1TensorEquiv (Dinv ℤ R) (-n - 2)).restrictScalars ℤ).trans (absoluteSerreDuality R n)

end ArithCoh.P1Cech
