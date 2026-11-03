import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Exterior powers commute with base change for finite projective modules

Deligne §1.1 (D1). For `R → S` and an `R`-module `M`:
* `extBC n : S ⊗[R] ⋀[R]^n M → ⋀[S]^n (S ⊗[R] M)`. It sends
  `s ⊗ (m₁ ∧ ⋯ ∧ mₙ) ↦ s · (1⊗m₁) ∧ ⋯ ∧ (1⊗mₙ)` (`extBC_tmul`) and is natural
  (`extBC_naturality`).
* It is bijective when `M` is free, since it sends basis to basis (`extBC_bijective_of_basis`).
  A retract argument extends this to `M` finite projective (`extBC_bijective`).
* `extBCEquiv` is the resulting isomorphism.
-/

noncomputable section

open TensorProduct exteriorPower

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (n : ℕ)

/-- `m ↦ (1 ⊗ m₁) ∧ ⋯ ∧ (1 ⊗ mₙ)`, an `R`-alternating map. -/
def extBCAlt : M [⋀^Fin n]→ₗ[R] ⋀[S]^n (S ⊗[R] M) where
  toMultilinearMap :=
    ((ιMulti S n : (S ⊗[R] M) [⋀^Fin n]→ₗ[S] ⋀[S]^n (S ⊗[R] M)).toMultilinearMap.restrictScalars
      R).compLinearMap (fun _ => TensorProduct.mk R S M 1)
  map_eq_zero_of_eq' v i j h hij := by
    show ιMulti S n (fun k => (1 : S) ⊗ₜ[R] v k) = 0
    exact (ιMulti S n).map_eq_zero_of_eq _ (show (1 : S) ⊗ₜ[R] v i = (1 : S) ⊗ₜ[R] v j by rw [h]) hij

lemma extBCAlt_apply (m : Fin n → M) :
    extBCAlt S n m = ιMulti S n (fun i => (1 : S) ⊗ₜ[R] m i) := rfl

/-- `⋀[R]^n M → ⋀[S]^n (S ⊗ M)`, `R`-linearly. -/
def extBCR : ⋀[R]^n M →ₗ[R] ⋀[S]^n (S ⊗[R] M) := alternatingMapLinearEquiv (extBCAlt S n)

lemma extBCR_ιMulti (m : Fin n → M) :
    extBCR S n (ιMulti R n m) = ιMulti S n (fun i => (1 : S) ⊗ₜ[R] m i) := by
  rw [extBCR, alternatingMapLinearEquiv_apply_ιMulti, extBCAlt_apply]

/-- **The base-change map** `S ⊗ ⋀^n M → ⋀^n_S (S ⊗ M)`. -/
def extBC : S ⊗[R] ⋀[R]^n M →ₗ[S] ⋀[S]^n (S ⊗[R] M) := LinearMap.liftBaseChange S (extBCR S n)

lemma extBC_tmul (s : S) (m : Fin n → M) :
    extBC S n (s ⊗ₜ ιMulti R n m) = s • ιMulti S n (fun i => (1 : S) ⊗ₜ[R] m i) := by
  rw [extBC, LinearMap.liftBaseChange_tmul, extBCR_ιMulti]

lemma extBC_tmul' (s : S) (y : ⋀[R]^n M) : extBC S n (s ⊗ₜ y) = s • extBCR S n y := by
  rw [extBC, LinearMap.liftBaseChange_tmul]

lemma extBC_one_tmul (y : ⋀[R]^n M) : extBC S n ((1 : S) ⊗ₜ y) = extBCR S n y := by
  rw [extBC, LinearMap.liftBaseChange_tmul, one_smul]

/-- **Naturality** of `extBC`. -/
theorem extBC_naturality (f : M →ₗ[R] N) (x : S ⊗[R] ⋀[R]^n M) :
    extBC S n (LinearMap.baseChange S (map n f) x) = map n (LinearMap.baseChange S f) (extBC S n x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul s y =>
    rw [LinearMap.baseChange_tmul]
    have key : ∀ y : ⋀[R]^n M, extBCR S n (map n f y) =
        map n (LinearMap.baseChange S f) (extBCR S n y) := by
      intro y
      have hy : y ∈ Submodule.span R (Set.range (ιMulti R n)) := by
        rw [ιMulti_span]; trivial
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨m, rfl⟩ := hx
        rw [map_apply_ιMulti, extBCR_ιMulti, extBCR_ιMulti, map_apply_ιMulti]
        rfl
      | zero => simp
      | add x y _ _ hx hy => simp only [map_add, hx, hy]
      | smul c x _ hx => rw [map_smul, map_smul, hx, map_smul, LinearMap.map_smul_of_tower]
    rw [extBC_tmul', extBC_tmul', key, map_smul]

/-! ### The free case -/

/-- **On a free module, `extBC` sends the base-changed basis of `⋀^n M` to the basis of
`⋀^n (S ⊗ M)`.** -/
theorem extBC_basis {I : Type*} [LinearOrder I] (b : Module.Basis I R M)
    (t : Set.powersetCard I n) :
    extBC S n (((b.exteriorPower n).baseChange S) t) = (b.baseChange S).exteriorPower n t := by
  rw [Module.Basis.baseChange_apply, exteriorPower.basis_apply, exteriorPower.basis_apply,
    ιMulti_family, ιMulti_family, extBC_tmul, one_smul]
  congr 1
  funext i
  simp [Module.Basis.baseChange_apply]

theorem extBC_bijective_of_basis {I : Type*} [LinearOrder I] (b : Module.Basis I R M) :
    Function.Bijective (extBC (R := R) S n (M := M)) := by
  have h : (extBC (R := R) S n (M := M)) =
      (((b.exteriorPower n).baseChange S).equiv ((b.baseChange S).exteriorPower n)
        (Equiv.refl _)).toLinearMap :=
    ((b.exteriorPower n).baseChange S).ext fun t => by
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, extBC_basis]; rfl
  rw [h]
  exact LinearEquiv.bijective _

/-! ### The finite projective case -/

/-- **`extBC` is bijective for finite projective modules.** -/
theorem extBC_bijective [Module.Finite R M] [Module.Projective R M] :
    Function.Bijective (extBC (R := R) S n (M := M)) := by
  obtain ⟨r, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  have hF := extBC_bijective_of_basis S n (Pi.basisFun R (Fin r))
  set e := LinearEquiv.ofBijective _ hF
  have he : ∀ x, e x = extBC S n x := fun _ => rfl
  set ψ : ⋀[S]^n (S ⊗[R] M) →ₗ[S] S ⊗[R] ⋀[R]^n M :=
    LinearMap.baseChange S (map n f) ∘ₗ e.symm.toLinearMap ∘ₗ map n (LinearMap.baseChange S g)
  have hid : ∀ y, map n (LinearMap.baseChange S f) (map n (LinearMap.baseChange S g) y) = y := by
    intro y
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, ← LinearMap.baseChange_comp, hfg,
      LinearMap.baseChange_id, exteriorPower.map_id, LinearMap.id_apply]
  have hid' : ∀ x, LinearMap.baseChange S (map n f) (LinearMap.baseChange S (map n g) x) = x := by
    intro x
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← exteriorPower.map_comp, hfg, exteriorPower.map_id,
      LinearMap.baseChange_id, LinearMap.id_apply]
  refine ⟨Function.LeftInverse.injective (g := ψ) fun x => ?_,
    Function.RightInverse.surjective (g := ψ) fun y => ?_⟩
  · simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← extBC_naturality, ← he, LinearEquiv.symm_apply_apply, hid']
  · simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [extBC_naturality, ← he, LinearEquiv.apply_symm_apply, hid]

/-- **`S ⊗ ⋀^n M ≃ ⋀^n_S (S ⊗ M)`** for `M` finite projective. -/
def extBCEquiv [Module.Finite R M] [Module.Projective R M] :
    S ⊗[R] ⋀[R]^n M ≃ₗ[S] ⋀[S]^n (S ⊗[R] M) :=
  LinearEquiv.ofBijective _ (extBC_bijective S n)

lemma extBCEquiv_tmul [Module.Finite R M] [Module.Projective R M] (s : S) (m : Fin n → M) :
    extBCEquiv S n (s ⊗ₜ ιMulti R n m) = s • ιMulti S n (fun i => (1 : S) ⊗ₜ[R] m i) :=
  extBC_tmul (R := R) S n s m

end ArithCoh.Deligne
