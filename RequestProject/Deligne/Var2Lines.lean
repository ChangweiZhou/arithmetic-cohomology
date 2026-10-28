import RequestProject.Deligne.Norm

/-!
# VAR2 (7.5.1) as an assembly of line isomorphisms (D4c-1)

Over any commutative ring `R`, for invertible modules (lines). Deligne's construction of
(7.5.1),

  `(det Rf_*(L − 𝒪))^{⊗2} ≅ ⟨L, L ⊗ ω^{-1}⟩`,

for `L = 𝒪(D)` takes four inputs, and `var2Lines` combines them:

* `aL : λ(L) ≃ λ(𝒪) ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), L⟩)`: the divisor step (7.2.1) for `M = L`, with
  `M(−D) = 𝒪` (`twoChart_detDivisor`);
* `aω : λ(ω) ≃ λ(ω ⊗ L^{-1}) ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), ω⟩)`: the divisor step for `M = ω`, with
  `M(−D) = ω ⊗ L^{-1}`;
* `s₁ : λ(ω ⊗ L^{-1}) ≃ λ(L)` and `s₀ : λ(ω) ≃ λ(𝒪)`: Serre duality on determinant lines
  (`SerreData.det`).

**`var2Lines`** is then the isomorphism
`Hom(λ𝒪, LL) ⊗ Hom(λ𝒪, LL) ≃ Hom(⟨𝒪(D), ω⟩, ⟨𝒪(D), L⟩)`.
- The left side is `(λ(L) ⊗ λ(𝒪)^{-1})^{⊗2}`.
- The right side is `⟨𝒪(D), L⟩ ⊗ ⟨𝒪(D), ω⟩^{-1} = ⟨𝒪(D), L ⊗ ω^{-1}⟩ = ⟨L, L ⊗ ω^{-1}⟩`, using
  multiplicativity in the second slot (D3's `normTensor`).

Line isomorphisms used:
* `homSelfTensor : Y ≃ Hom(Λ, Λ ⊗ Y)`;
* `homTensorSelf : Dual Z ≃ Hom(Λ ⊗ Z, Λ)`;
* `homCancel : Hom(A, B) ≃ Hom(X ⊗ A, X ⊗ B)`.

All three are built from Mathlib's `Module.Invertible.rTensorEquiv` and D3's `homInvEquiv`.
-/

noncomputable section

open TensorProduct Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

section Lines

variable (Λ : Type*) [AddCommGroup Λ] [Module R Λ] [Module.Invertible R Λ]

/-- `Λ ⊗ Λ^∨ ≃ R`. -/
def lineContract : Λ ⊗[R] Module.Dual R Λ ≃ₗ[R] R :=
  (TensorProduct.comm R Λ (Module.Dual R Λ)).trans (Module.Invertible.linearEquiv R Λ)

variable {Λ}

/-- `Hom(A, B) ≃ Hom(Λ ⊗ A, Λ ⊗ B)`. -/
def homCancel (A B : Type*) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] :
    (A →ₗ[R] B) ≃ₗ[R] (Λ ⊗[R] A →ₗ[R] Λ ⊗[R] B) :=
  (Module.Invertible.rTensorEquiv A B (lineContract Λ)).trans
    (LinearEquiv.arrowCongr (TensorProduct.comm R A Λ) (TensorProduct.comm R B Λ))

/-- `Y ≃ Hom(Λ, Λ ⊗ Y)`. -/
def homSelfTensor (Y : Type*) [AddCommGroup Y] [Module R Y] :
    Y ≃ₗ[R] (Λ →ₗ[R] Λ ⊗[R] Y) :=
  (LinearMap.ringLmapEquivSelf R R Y).symm.trans
    ((homCancel (Λ := Λ) R Y).trans
      (LinearEquiv.arrowCongr (TensorProduct.rid R Λ) (LinearEquiv.refl R _)))

/-- `Dual Z ≃ Hom(Λ ⊗ Z, Λ)`. -/
def homTensorSelf (Z : Type*) [AddCommGroup Z] [Module R Z] :
    Module.Dual R Z ≃ₗ[R] (Λ ⊗[R] Z →ₗ[R] Λ) :=
  (homCancel (Λ := Λ) Z R).trans
    (LinearEquiv.arrowCongr (LinearEquiv.refl R _) (TensorProduct.rid R Λ))

end Lines

/-! ### The VAR2 assembly -/

variable {LO LL Lw LwL X NL Nω : Type*} [AddCommGroup LO] [Module R LO] [AddCommGroup LL]
  [Module R LL] [AddCommGroup Lw] [Module R Lw] [AddCommGroup LwL] [Module R LwL]
  [AddCommGroup X] [Module R X] [AddCommGroup NL] [Module R NL] [AddCommGroup Nω] [Module R Nω]
  [Module.Invertible R LO] [Module.Invertible R LwL] [Module.Invertible R X]
  [Module.Invertible R Nω]

/-- **Deligne (7.5.1) as an assembly of line isomorphisms**:
`Hom(λ𝒪, LL)^{⊗2} ≃ Hom(⟨𝒪(D), ω⟩, ⟨𝒪(D), L⟩)`. -/
def var2Lines (aL : LL ≃ₗ[R] LO ⊗[R] (X ⊗[R] NL)) (aω : Lw ≃ₗ[R] LwL ⊗[R] (X ⊗[R] Nω))
    (s1 : LwL ≃ₗ[R] LL) (s0 : Lw ≃ₗ[R] LO) :
    (LO →ₗ[R] LL) ⊗[R] (LO →ₗ[R] LL) ≃ₗ[R] (Nω →ₗ[R] NL) :=
  -- first factor: `Hom(λ𝒪, LL) ≃ X ⊗ N_L`
  let e1 : (LO →ₗ[R] LL) ≃ₗ[R] X ⊗[R] NL :=
    (LinearEquiv.arrowCongr (LinearEquiv.refl R LO) aL).trans
      (homSelfTensor (Λ := LO) (X ⊗[R] NL)).symm
  -- second factor: `Hom(λ𝒪, LL) ≃ Hom(Lw, λ(ωL⁻¹)) ≃ Dual (X ⊗ N_ω)`
  let e2 : (LO →ₗ[R] LL) ≃ₗ[R] Module.Dual R (X ⊗[R] Nω) :=
    (LinearEquiv.arrowCongr s0.symm s1.symm).trans
      ((LinearEquiv.arrowCongr aω (LinearEquiv.refl R LwL)).trans
        (homTensorSelf (Λ := LwL) (X ⊗[R] Nω)).symm)
  (TensorProduct.congr e1 e2).trans
    ((homInvEquiv (X ⊗[R] Nω) (X ⊗[R] NL)).symm.trans (homCancel (Λ := X) Nω NL).symm)

end ArithCoh.Deligne
