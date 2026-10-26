module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Tactic
public import RequestProject.PNCohomology.ExtResolutionAcyclicCore
public import RequestProject.PNCohomology.ExtResolutionClassCore
public import RequestProject.PNCohomology.ExtResolutionStagesCore

/-!
# Iteration 3 (VII, abstract part): computing `Ext` by a resolution with `Ext`-acyclic terms

Let `C` be an abelian category and

  `⋯ → K 2 → K 1 → K 0`        (differentials `d p : K (p+1) ⟶ K p`, `d ∘ d = 0`)

a complex.  Put `Z 0 = K 0`, `π 0 = d 0`, and recursively `Z (p+1) = ker (π p)`,
`π (p+1) : K (p+2) ⟶ Z (p+1)` the factorisation of `d (p+1)`.

* `epi_π`: if `Hom(K •, I)` is exact for every injective `I` (and `d 0 ≫ g = 0 → g = 0`), then
  every `π p` is an epimorphism, so `0 → Z (p+1) → K (p+1) → Z p → 0` is short exact.
* `extMap`: for any `F`, a Čech-type cocycle `c : K (m+2) ⟶ F` (`d (m+2) ≫ c = 0`) defines a class
  in `Ext^{m+1}(K 0, F)` (Yoneda product with the iterated extension class of the short exact
  sequences).  It is additive and natural in `F` (`extMap_comp`).
* `extMap_surjective`, `extMap_eq_zero_iff`: if moreover `Ext^j(K (p+1), F) = 0` for all `j > 0`
  and all `p`, then every class is represented by a cocycle, and a cocycle represents `0` exactly
  when it is a coboundary `d (m+1) ≫ ψ`.

This is the all-degree comparison theorem in the form needed for the Čech complex of a finite
cover whose intersections have no higher cohomology.
-/

@[expose] public section

noncomputable section

universe w v u

namespace ArithCoh.ExtRes

open CategoryTheory Limits Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : ℕ → C) (d : ∀ p, K (p + 1) ⟶ K p) (dd : ∀ p, d (p + 1) ≫ d p = 0)

/-! ### Epimorphism criterion -/

section Epi

variable [EnoughInjectives C]

end Epi

/-! ### The comparison map -/

section Ext

variable [HasExt.{w} C] (hepi : ∀ p, Epi (π K d dd p))
include hepi

variable {F : C}

omit [HasExt.{w} C] in
omit [HasExt.{w} C] in
omit [HasExt.{w} C] in
omit [HasExt.{w} C] in
/-! ### Dimension shifting -/

variable (hF : ∀ p j, 0 < j → ∀ x : Ext (K (p + 1)) F j, x = 0)
include hF

end Ext

end ArithCoh.ExtRes
