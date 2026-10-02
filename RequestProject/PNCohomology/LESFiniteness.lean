module

public import RequestProject.BaseLinear.SheafAction

/-!
# Iteration 3 (item 6, abstract part): finiteness through the long exact sequence

Let `0 → F₁ → F₂ → F₃ → 0` be a short exact sequence of abelian sheaves on a topological space,
each carrying an action of a commutative ring `R` by sheaf endomorphisms, and let both maps commute
with the actions.  Then the maps of the long exact sequence of Mathlib's derived-functor sheaf
cohomology `Sheaf.H'` are `R`-linear (`H'mapR`, `extConnR`; the connecting map uses
`extClass_naturality`), and over a Noetherian ring:

* `finite_H_X₃_of_short_exact`: if all `H^q(U, F₁)` and `H^q(U, F₂)` are finite `R`-modules, so
  are all `H^q(U, F₃)`;
* `finite_H_X₂_of_short_exact`: if all `H^q(U, F₁)` and `H^q(U, F₃)` are finite, so are all
  `H^q(U, F₂)`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace Limits

namespace ArithCoh.SheafCoh

variable {X : TopCat.{u}} {R : Type u} [CommRing R]

/-- Finiteness of the middle term of an exact sequence `A → B → C` of modules over a Noetherian
ring, when `A` and `C` are finite. -/
theorem module_finite_of_exact [IsNoetherianRing R] {A B C : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [Module.Finite R A]
    [Module.Finite R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : LinearMap.range f = LinearMap.ker g) : Module.Finite R B := by
  haveI : IsNoetherian R A := isNoetherian_of_isNoetherianRing_of_finite R A
  haveI : IsNoetherian R C := isNoetherian_of_isNoetherianRing_of_finite R C
  haveI : IsNoetherian R B := isNoetherian_of_range_eq_ker f g h
  infer_instance

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

section Maps

variable {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  (ρF : SheafRAction R F) (ρG : SheafRAction R G)

/-- A morphism of sheaves commuting with the `R`-actions induces an `R`-linear map on sheaf
cohomology. -/
def H'mapR (ψ : F ⟶ G) (hψ : ∀ r, ρF.act r ≫ ψ = ψ ≫ ρG.act r) (q : ℕ) (U : Opens X) :
    RH ρF q U →ₗ[R] RH ρG q U where
  toFun := H'map ψ q U
  map_add' := map_add _
  map_smul' r x := by
    change H'map ψ q U (H'map (ρF.act r) q U x) = H'map (ρG.act r) q U (H'map ψ q U x)
    rw [← H'map_comp, ← H'map_comp, hψ]

lemma H'mapR_apply (ψ : F ⟶ G) (hψ : ∀ r, ρF.act r ≫ ψ = ψ ≫ ρG.act r) (q : ℕ) (U : Opens X)
    (x : RH ρF q U) : H'mapR ρF ρG ψ hψ q U x = H'map ψ q U x := rfl

end Maps

section ShortExact

variable {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  (hS : S.ShortExact) (ρ₁ : SheafRAction R S.X₁) (ρ₂ : SheafRAction R S.X₂)
  (ρ₃ : SheafRAction R S.X₃)
  (hf : ∀ r, ρ₁.act r ≫ S.f = S.f ≫ ρ₂.act r) (hg : ∀ r, ρ₂.act r ≫ S.g = S.g ≫ ρ₃.act r)

/-- The action of `r` as an endomorphism of the short complex `S`. -/
def shortActHom (r : R) : S ⟶ S where
  τ₁ := ρ₁.act r
  τ₂ := ρ₂.act r
  τ₃ := ρ₃.act r
  comm₁₂ := hf r
  comm₂₃ := hg r

include hf hg in
/-- **The connecting map of the long exact sequence is `R`-linear.** -/
def extConnR (q : ℕ) (U : Opens X) : RH ρ₃ q U →ₗ[R] RH ρ₁ (q + 1) U where
  toFun x := Abelian.Ext.comp (x : S.X₃.H' q U) hS.extClass rfl
  map_add' x y := Abelian.Ext.add_comp _ _ _ _
  map_smul' r x := by
    rw [RingHom.id_apply, RH.smul_def, RH.smul_def, H'map_apply, H'map_apply]
    symm
    have h := extClass_naturality hS hS (shortActHom ρ₁ ρ₂ ρ₃ hf hg r)
    rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_second_deg_zero]
    exact congrArg (fun e => x.comp e rfl) h

lemma extConnR_apply (q : ℕ) (U : Opens X) (x : RH ρ₃ q U) :
    extConnR hS ρ₁ ρ₂ ρ₃ hf hg q U x = Abelian.Ext.comp (x : S.X₃.H' q U) hS.extClass rfl := rfl

/-- Exactness of `H^q(F₂) → H^q(F₃) → H^{q+1}(F₁)`. -/
theorem range_H'mapR_g_eq_ker_extConnR (q : ℕ) (U : Opens X) :
    LinearMap.range (H'mapR ρ₂ ρ₃ S.g hg q U) =
      LinearMap.ker (extConnR hS ρ₁ ρ₂ ρ₃ hf hg q U) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker, extConnR_apply, H'mapR_apply, H'map_apply,
      Abelian.Ext.comp_assoc_of_second_deg_zero, ShortComplex.ShortExact.comp_extClass,
      Abelian.Ext.comp_zero]
  · intro hx
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS (x : S.X₃.H' q U) rfl hx
    exact ⟨y, hy⟩

include hS in
/-- Exactness of `H^q(F₁) → H^q(F₂) → H^q(F₃)`. -/
theorem range_H'mapR_f_eq_ker_H'mapR_g (q : ℕ) (U : Opens X) :
    LinearMap.range (H'mapR ρ₁ ρ₂ S.f hf q U) = LinearMap.ker (H'mapR ρ₂ ρ₃ S.g hg q U) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker, H'mapR_apply, H'mapR_apply, ← H'map_comp, S.zero, H'map_zero]
  · intro hx
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS (x : S.X₂.H' q U) hx
    exact ⟨y, hy⟩

include hS hf hg in
/-- **Cokernel step.** Over a Noetherian ring, if every `H^q(U, F₁)` and `H^q(U, F₂)` is a
finite `R`-module, then so is every `H^q(U, F₃)`. -/
theorem finite_H_X₃_of_short_exact [IsNoetherianRing R] (U : Opens X)
    (h₁ : ∀ q, Module.Finite R (RH ρ₁ q U)) (h₂ : ∀ q, Module.Finite R (RH ρ₂ q U)) (q : ℕ) :
    Module.Finite R (RH ρ₃ q U) :=
  module_finite_of_exact (H'mapR ρ₂ ρ₃ S.g hg q U) (extConnR hS ρ₁ ρ₂ ρ₃ hf hg q U)
    (range_H'mapR_g_eq_ker_extConnR hS ρ₁ ρ₂ ρ₃ hf hg q U)

include hS hf hg in
/-- **Extension step.** Over a Noetherian ring, if every `H^q(U, F₁)` and `H^q(U, F₃)` is a
finite `R`-module, then so is every `H^q(U, F₂)`. -/
theorem finite_H_X₂_of_short_exact [IsNoetherianRing R] (U : Opens X)
    (h₁ : ∀ q, Module.Finite R (RH ρ₁ q U)) (h₃ : ∀ q, Module.Finite R (RH ρ₃ q U)) (q : ℕ) :
    Module.Finite R (RH ρ₂ q U) :=
  module_finite_of_exact (H'mapR ρ₁ ρ₂ S.f hf q U) (H'mapR ρ₂ ρ₃ S.g hg q U)
    (range_H'mapR_f_eq_ker_H'mapR_g hS ρ₁ ρ₂ ρ₃ hf hg q U)

end ShortExact

end ArithCoh.SheafCoh
