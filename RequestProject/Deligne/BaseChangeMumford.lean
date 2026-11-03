import RequestProject.Deligne.BaseChangeLines
import RequestProject.Deligne.MumfordRigidity

/-!
# Base change of isomorphisms of lines; `MumfordIso.baseChange`; rigidity (worker C, MT5)

**General** (any commutative rings `R → S`).

* `homMap hα β` (`f ↦ f_S`, `f_S (α a) = β (f a)`): Mathlib's `linearMapLeftRightHom`. It is a
  base change when `A` is free and finite (`IsBaseChange.linearMapLeftRight`; duals:
  `IsBaseChange.dual`). The projective (non-free invertible) case is not proved here.
* `Compat α β μ μ'`, `isoBC`, `isoBC_compat`, `compat_unique`: the base change of an
  isomorphism exists and is the unique compatible one.
* `compat_smul`: if `μ' = c · μ` then `μ'_S = c · μ_S`. **`rigid_bc`**: over `R` with units `±1`,
  compatible base changes of two isomorphisms agree up to the **same** sign.
* **`mumfordBC`** (`MumfordIso.baseChange`), `MumfordCompat`, `mumfordBC_compat`,
  `mumfordBC_unique`: base change of `μ : λ(𝒪)^{⊗12} ≃ W` along base-change maps of `λ(𝒪)` and
  `W`.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.BC

variable {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S]

section Iso

variable {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {A' B' : Type u} [AddCommGroup A'] [Module R A'] [Module S A'] [IsScalarTower R S A']
  [AddCommGroup B'] [Module R B'] [Module S B'] [IsScalarTower R S B']

/-- The base-change map of `Hom(A, B)`: `f ↦ f_S` with `f_S (α a) = β (f a)`
(Mathlib's `IsBaseChange.linearMapLeftRightHom`). -/
abbrev homMap {α : A →ₗ[R] A'} (hα : IsBaseChange S α) (β : B →ₗ[R] B') :
    (A →ₗ[R] B) →ₗ[R] (A' →ₗ[S] B') :=
  IsBaseChange.linearMapLeftRightHom hα β

lemma homMap_apply {α : A →ₗ[R] A'} (hα : IsBaseChange S α) (β : B →ₗ[R] B') (f : A →ₗ[R] B)
    (a : A) : homMap hα β f (α a) = β (f a) :=
  IsBaseChange.linearMapLeftRightHom_comp_apply hα β f a

/-- `μ' : A' ≃ B'` (over `S`) is **compatible** with `μ : A ≃ B` (over `R`) along the
base-change maps `α`, `β`: `μ' (α a) = β (μ a)`. -/
def Compat (α : A →ₗ[R] A') (β : B →ₗ[R] B') (μ : A ≃ₗ[R] B) (μ' : A' ≃ₗ[S] B') : Prop :=
  ∀ a, μ' (α a) = β (μ a)

/-- **The base change of an isomorphism** along `IsBaseChange` maps. -/
def isoBC {α : A →ₗ[R] A'} {β : B →ₗ[R] B'} (hα : IsBaseChange S α) (hβ : IsBaseChange S β)
    (μ : A ≃ₗ[R] B) : A' ≃ₗ[S] B' :=
  hα.equiv.symm.trans ((LinearEquiv.baseChange R S A B μ).trans hβ.equiv)

theorem isoBC_compat {α : A →ₗ[R] A'} {β : B →ₗ[R] B'} (hα : IsBaseChange S α)
    (hβ : IsBaseChange S β) (μ : A ≃ₗ[R] B) : Compat α β μ (isoBC hα hβ μ) := fun a => by
  simp [isoBC, IsBaseChange.equiv_symm_apply, LinearEquiv.baseChange, hβ.equiv_tmul]

omit [IsScalarTower R S B'] in
/-- A compatible isomorphism is unique: it is `isoBC`. -/
theorem compat_unique {α : A →ₗ[R] A'} {β : B →ₗ[R] B'} (hα : IsBaseChange S α)
    {μ : A ≃ₗ[R] B} {μ' μ'' : A' ≃ₗ[S] B'} (h' : Compat α β μ μ') (h'' : Compat α β μ μ'') :
    μ' = μ'' :=
  LinearEquiv.toLinearMap_injective (hα.algHom_ext _ _ fun a => by
    simp only [LinearEquiv.coe_coe, h' a, h'' a])

/-- **Units transport along base change.** If `μ' = c · μ` over `R` and both are compatible with
`μ_S`, `μ'_S`, then `μ'_S = c · μ_S` over `S`. -/
theorem compat_smul {α : A →ₗ[R] A'} {β : B →ₗ[R] B'} (hα : IsBaseChange S α)
    {μ μ' : A ≃ₗ[R] B} {μS μS' : A' ≃ₗ[S] B'} (h : Compat α β μ μS) (h' : Compat α β μ' μS')
    {c : R} (hc : ∀ a, μ' a = c • μ a) : ∀ x, μS' x = algebraMap R S c • μS x := by
  have := hα.algHom_ext μS'.toLinearMap (algebraMap R S c • μS.toLinearMap) fun a => by
    simp only [LinearEquiv.coe_coe, LinearMap.smul_apply, h' a, h a, hc, LinearMap.map_smul_of_tower,
      algebraMap_smul]
  exact fun x => LinearMap.congr_fun this x

end Iso

section Rigid

variable {A B : Type u} [AddCommGroup A] [Module R A] [Module.Invertible R A] [AddCommGroup B]
  [Module R B]
  {A' B' : Type u} [AddCommGroup A'] [Module R A'] [Module S A'] [IsScalarTower R S A']
  [AddCommGroup B'] [Module R B'] [Module S B'] [IsScalarTower R S B']

/-- **Rigidity with base change.** Over `R` with units `±1`, two isomorphisms `μ, μ'` agree up to a
sign `ε`; any isomorphisms `μ_S, μ'_S` over `S` compatible with them along a base change
(`IsBaseChange` on the source) agree up to the **same** sign. -/
theorem rigid_bc (hR : ∀ c : Rˣ, (c : R) = 1 ∨ (c : R) = -1) {α : A →ₗ[R] A'}
    {β : B →ₗ[R] B'} (hα : IsBaseChange S α) {μ μ' : A ≃ₗ[R] B} {μS μS' : A' ≃ₗ[S] B'}
    (h : Compat α β μ μS) (h' : Compat α β μ' μS') :
    ((∀ a, μ' a = μ a) ∧ ∀ x, μS' x = μS x) ∨ ((∀ a, μ' a = -μ a) ∧ ∀ x, μS' x = -μS x) := by
  obtain ⟨c, hc⟩ := RR.iso_eq_unit_smul μ μ'
  have hS := compat_smul hα h h' hc
  rcases hR c with e | e
  · left
    exact ⟨fun a => by rw [hc, e, one_smul], fun x => by rw [hS, e, map_one, one_smul]⟩
  · right
    exact ⟨fun a => by rw [hc, e, neg_one_smul], fun x => by
      rw [hS, e, map_neg, map_one, neg_one_smul]⟩

end Rigid

section Mumford

variable {LO W : Type u} [AddCommGroup LO] [Module R LO] [AddCommGroup W] [Module R W]
  {LO' W' : Type u} [AddCommGroup LO'] [Module R LO'] [Module S LO'] [IsScalarTower R S LO']
  [AddCommGroup W'] [Module R W'] [Module S W'] [IsScalarTower R S W']

/-- `μ_S` is the base change of the Mumford isomorphism `μ` along `α : λ(𝒪) → λ(𝒪_S)` and
`γ : W → W_S`. -/
abbrev MumfordCompat (α : LO →ₗ[R] LO') (γ : W →ₗ[R] W') (μ : RR.MumfordIso R LO W)
    (μS : RR.MumfordIso S LO' W') : Prop :=
  Compat (powMap (S := S) α 12) γ μ μS

/-- **`MumfordIso.baseChange`**: the base change of `μ : λ(𝒪)^{⊗12} ≃ W` along base-change maps
of the lines (`IsBaseChange`). -/
def mumfordBC {α : LO →ₗ[R] LO'} {γ : W →ₗ[R] W'} (hα : IsBaseChange S α)
    (hγ : IsBaseChange S γ) (μ : RR.MumfordIso R LO W) : RR.MumfordIso S LO' W' :=
  isoBC (powMap_isBaseChange hα 12) hγ μ

theorem mumfordBC_compat {α : LO →ₗ[R] LO'} {γ : W →ₗ[R] W'} (hα : IsBaseChange S α)
    (hγ : IsBaseChange S γ) (μ : RR.MumfordIso R LO W) :
    MumfordCompat α γ μ (mumfordBC hα hγ μ) :=
  isoBC_compat _ _ μ

/-- The base change of `μ` is the only compatible isomorphism. -/
theorem mumfordBC_unique {α : LO →ₗ[R] LO'} {γ : W →ₗ[R] W'} (hα : IsBaseChange S α)
    (hγ : IsBaseChange S γ) {μ : RR.MumfordIso R LO W} {μS : RR.MumfordIso S LO' W'}
    (h : MumfordCompat α γ μ μS) : μS = mumfordBC hα hγ μ :=
  compat_unique (powMap_isBaseChange hα 12) h (mumfordBC_compat hα hγ μ)

end Mumford

end ArithCoh.Deligne.BC
