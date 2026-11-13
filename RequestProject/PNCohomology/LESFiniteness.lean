module

public import RequestProject.BaseLinear.SheafAction
public import RequestProject.PNCohomology.LESFinitenessCore
public import RequestProject.PNCohomology.SheafLinearLESCore
public import RequestProject.SheafCohomology.SheafActionCohomologyCore
public import RequestProject.PNCohomology.ModuleFiniteExactCore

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

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

section Maps

variable {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  (ρF : SheafRAction R F) (ρG : SheafRAction R G)

end Maps

section ShortExact

variable {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  (hS : S.ShortExact) (ρ₁ : SheafRAction R S.X₁) (ρ₂ : SheafRAction R S.X₂)
  (ρ₃ : SheafRAction R S.X₃)
  (hf : ∀ r, ρ₁.act r ≫ S.f = S.f ≫ ρ₂.act r) (hg : ∀ r, ρ₂.act r ≫ S.g = S.g ≫ ρ₃.act r)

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
