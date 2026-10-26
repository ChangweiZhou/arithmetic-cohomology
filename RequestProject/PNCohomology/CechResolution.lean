module

public import RequestProject.PNCohomology.ExtResolution
public import RequestProject.PNCohomology.SheafCech
public import RequestProject.SheafCohomology.H0Sections
public import RequestProject.SheafCohomology.MayerVietorisNaturality
public import RequestProject.PNCohomology.CechDerivedClassCore
public import RequestProject.PNCohomology.CechDerivedComparisonCore
public import RequestProject.PNCohomology.CechDerivedNaturalityCore
public import RequestProject.PNCohomology.CechFreeResolutionCore
public import RequestProject.PNCohomology.CechInjectiveResolutionCore

/-!
# Iteration 3 (VII): the Čech resolution and the all-degree Čech ↔ derived comparison

Let `O` be a finite system of opens (`OpenSys`, `O I = ⋂_{i ∈ I} Uᵢ` inside `O ∅`) on a
topological space `X`.  We build the **Čech resolution**

  `K p = ⨁_{|I| = p} ℤ[O I]`,   `d p : K (p+1) ⟶ K p`   (alternating sum of the maps `ℤ[O J] ⟶ ℤ[O (J∖i)]`)

in the abelian category of abelian sheaves, where `ℤ[W]` is the free abelian sheaf on `W`
(`Hom(ℤ[W], G) = G(W)`).  Then `Hom(K p, G)` is the group of Čech cochains of `G` of cardinality
`p` (`toCoch`, `toCoch_bijective`) and `d` becomes the alternating Čech differential
(`toCoch_d`).

* `dK_dK`: `d ∘ d = 0`, from the Čech identity `System.d_d`;
* `epi_π`: the resolution is exact, because `Hom(K •, I)` is exact for injective `I`
  (`injective_exactAt`) and `O ∅ = ⋃ O {i}`;
* **`cechClass_surjective`, `cechClass_eq_zero_iff` (C2)**: if `H^j(O I, F) = 0` for every
  nonempty `I` and `j > 0`, then the Čech cocycles of cardinality `m + 2` modulo coboundaries
  compute Mathlib's derived-functor cohomology `F.H' (m + 1) (O ∅)` — for every `m`;
* `cechClass_map`: naturality in the sheaf (used for `R`-linearity).
-/

@[expose] public section

noncomputable section

universe u u'

namespace ArithCoh.CechRes

open CategoryTheory Limits Opposite TopologicalSpace Finset Abelian
  ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys

variable {X : TopCat.{u}}

instance (X : TopCat.{u}) : HasFiniteBiproducts (Sh X) := Abelian.hasFiniteBiproducts

variable {ι : Type u'} [LinearOrder ι] [Fintype ι] (O : OpenSys X ι)

omit [Fintype ι] in
/-! ### Exactness of the resolution -/

variable [EnoughInjectives (Sh X)]

/-! ### The comparison theorem (C2) -/

omit [LinearOrder ι] [Fintype ι] in
variable [HasExt.{u} (Sh X)] (hcov : O.O ∅ ≤ ⨆ i, O.O {i})

omit [EnoughInjectives (Sh X)] [HasExt.{u} (Sh X)] in
omit [EnoughInjectives (Sh X)] in
omit [EnoughInjectives (Sh X)] in
variable {O hcov} {F : Sh X}
  (hacyc : ∀ I : Finset ι, I.Nonempty → ∀ j, 0 < j → Subsingleton (F.H' j (O.O I)))
include hacyc

omit hacyc

end ArithCoh.CechRes
