import RequestProject.Deligne.RRLinePow

/-!
# Base change of lines: tensor products and tensor powers (worker C, MT5)

Base change along `R → S` in Mathlib's `IsBaseChange` form: `α : A →ₗ[R] A'` (with `A'` an
`S`-module) is a base change if `S ⊗[R] A ≃ A'` through it. **General** (any commutative rings,
any modules).

* `isBaseChange_comp_equiv`, `isBaseChange_equiv_comp`: stable under equivalences.
* `tensorMap α β` (`a ⊗ b ↦ α a ⊗ β b`), **`tensorMap_isBaseChange`**: `S ⊗ (A ⊗ B) ≃ A' ⊗_S B'`
  (Mathlib's `distribBaseChange`).
* `powMap α n` (`⊗ aᵢ ↦ ⊗ α aᵢ`), **`powMap_isBaseChange`**: `S ⊗ A^{⊗n} ≃ A'^{⊗n}`, by induction
  through `RR.powSucc` (`powSucc_tprod`, `powMap_succ`).
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.BC

variable {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S]

section Comp

variable {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {A' B' : Type u} [AddCommGroup A'] [Module R A'] [Module S A'] [IsScalarTower R S A']
  [AddCommGroup B'] [Module R B'] [Module S B'] [IsScalarTower R S B']

/-- Precomposition with an `R`-linear equivalence preserves `IsBaseChange`. -/
lemma isBaseChange_comp_equiv {f : B →ₗ[R] B'} (hf : IsBaseChange S f) (φ : A ≃ₗ[R] B) :
    IsBaseChange S (f ∘ₗ φ.toLinearMap) :=
  IsBaseChange.of_equiv ((φ.baseChange R S A B).trans hf.equiv) fun x => by
    simp [LinearEquiv.baseChange, hf.equiv_tmul]

/-- Postcomposition with an `S`-linear equivalence preserves `IsBaseChange`. -/
lemma isBaseChange_equiv_comp {f : A →ₗ[R] A'} (hf : IsBaseChange S f) (ψ : A' ≃ₗ[S] B') :
    IsBaseChange S ((ψ.toLinearMap.restrictScalars R) ∘ₗ f) :=
  IsBaseChange.of_equiv (hf.equiv.trans ψ) fun x => by
    simp [hf.equiv_tmul]

end Comp

section Tensor

variable {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {A' B' : Type u} [AddCommGroup A'] [Module R A'] [Module S A'] [IsScalarTower R S A']
  [AddCommGroup B'] [Module R B'] [Module S B'] [IsScalarTower R S B']

/-- The base-change map of a tensor product, `a ⊗ b ↦ α a ⊗ β b`. -/
def tensorMap (α : A →ₗ[R] A') (β : B →ₗ[R] B') : A ⊗[R] B →ₗ[R] A' ⊗[S] B' :=
  TensorProduct.lift ((((TensorProduct.mk S A' B').restrictScalars₁₂ R R)).compl₁₂ α β)

@[simp] lemma tensorMap_tmul (α : A →ₗ[R] A') (β : B →ₗ[R] B') (a : A) (b : B) :
    tensorMap (S := S) α β (a ⊗ₜ b) = α a ⊗ₜ β b := rfl

/-- **Base change of a tensor product.** -/
theorem tensorMap_isBaseChange {α : A →ₗ[R] A'} {β : B →ₗ[R] B'} (hα : IsBaseChange S α)
    (hβ : IsBaseChange S β) : IsBaseChange S (tensorMap (S := S) α β) :=
  IsBaseChange.of_equiv ((AlgebraTensorModule.distribBaseChange R S A B).trans
      (AlgebraTensorModule.congr hα.equiv hβ.equiv)) fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [AlgebraTensorModule.distribBaseChange, hα.equiv_tmul, hβ.equiv_tmul]
    | add x y hx hy => rw [tmul_add, map_add, hx, hy, map_add]

end Tensor

section Pow

lemma powSucc_tprod {K : Type u} [CommRing K] {M : Type u} [AddCommGroup M] [Module K M] (n : ℕ)
    (a : Fin (n + 1) → M) :
    RR.powSucc M n (PiTensorProduct.tprod K a) =
      PiTensorProduct.tprod K (fun i : Fin n => a i.castSucc) ⊗ₜ a (Fin.last n) := by
  have ha : a = Fin.append (fun i : Fin n => a i.castSucc) (fun _ : Fin 1 => a (Fin.last n)) := by
    rw [Fin.append_right_eq_snoc]
    exact (Fin.snoc_init_self a).symm
  rw [RR.powSucc, LinearEquiv.trans_apply, (LinearEquiv.symm_apply_eq _).mpr (show
      TensorPower.mulEquiv (PiTensorProduct.tprod K (fun i : Fin n => a i.castSucc) ⊗ₜ
        PiTensorProduct.tprod K (fun _ : Fin 1 => a (Fin.last n))) = PiTensorProduct.tprod K a by
      rw [← TensorPower.gMul_def, TensorPower.tprod_mul_tprod, ← ha]).symm, congr_tmul,
    LinearEquiv.refl_apply, RR.powOne, PiTensorProduct.subsingletonEquiv_apply_tprod]

variable {A : Type u} [AddCommGroup A] [Module R A]
  {A' : Type u} [AddCommGroup A'] [Module R A'] [Module S A'] [IsScalarTower R S A']

/-- The base-change map of a tensor power, `⊗ aᵢ ↦ ⊗ α aᵢ`. -/
def powMap (α : A →ₗ[R] A') (n : ℕ) : ⨂[R]^n A →ₗ[R] ⨂[S]^n A' :=
  PiTensorProduct.lift
    (((PiTensorProduct.tprod S).restrictScalars R).compLinearMap fun _ : Fin n => α)

@[simp] lemma powMap_tprod (α : A →ₗ[R] A') (n : ℕ) (a : Fin n → A) :
    powMap (S := S) α n (PiTensorProduct.tprod R a) = PiTensorProduct.tprod S (fun i => α (a i)) := by
  simp [powMap]

lemma powMap_succ (α : A →ₗ[R] A') (n : ℕ) :
    powMap (S := S) α (n + 1) =
      ((RR.powSucc A' n).symm.toLinearMap.restrictScalars R) ∘ₗ
        tensorMap (S := S) (powMap (S := S) α n) α ∘ₗ (RR.powSucc A n).toLinearMap := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    powSucc_tprod, tensorMap_tmul, powMap_tprod, LinearMap.restrictScalars_apply]
  rw [eq_comm, LinearEquiv.symm_apply_eq, powSucc_tprod]

/-- **Base change of a tensor power.** -/
theorem powMap_isBaseChange {α : A →ₗ[R] A'} (hα : IsBaseChange S α) :
    ∀ n, IsBaseChange S (powMap (S := S) α n)
  | 0 => IsBaseChange.of_equiv
      ((AlgebraTensorModule.congr (LinearEquiv.refl S S) (RR.powZero A)).trans
        ((AlgebraTensorModule.rid R S S).trans (RR.powZero A').symm)) fun x => by
      induction x using PiTensorProduct.induction_on with
      | smul_tprod r f =>
        have hf : f = Fin.elim0 := funext fun i => i.elim0
        subst hf
        simp only [RR.powZero, LinearEquiv.trans_apply, PiTensorProduct.isEmptyEquiv_symm_apply]
        rw [AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
          LinearEquiv.map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod,
          AlgebraTensorModule.rid_tmul, LinearMap.map_smul_of_tower, powMap_tprod,
          show (fun i : Fin 0 => α i.elim0) = isEmptyElim from funext fun i => i.elim0]
        simp
      | add x y hx hy => rw [tmul_add, map_add, hx, hy, map_add]
  | n + 1 => by
      rw [powMap_succ]
      exact isBaseChange_equiv_comp (isBaseChange_comp_equiv
        (tensorMap_isBaseChange (powMap_isBaseChange hα n) hα) _) _

end Pow

end ArithCoh.Deligne.BC
