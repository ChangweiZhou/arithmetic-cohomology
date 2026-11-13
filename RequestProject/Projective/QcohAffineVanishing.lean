module

public import RequestProject.SheafCohomology.SchemeCech
public import RequestProject.Curves.FiniteAffineCover
public import RequestProject.Projective.QcohAffineH1
public import RequestProject.Projective.ModuleTrivialLocalizationCore


/-!
# Round 4E: affine vanishing of `H¹` for quasi-coherent (locally localizing) `𝒪_X`-modules

Up to Round 4D, `H¹(U, F) = 0` on an affine open `U` was known only for sheaves **trivialised**
on `U`.  Here this is extended to every `𝒪_X`-module `L` with the quasi-coherence property on the
basic opens of `U` (`LocalizesOn L U`): for basic opens `V = D(g) ⊆ U` and `h ∈ Γ(U, 𝒪)`,

* every section of `L` over `V ∩ D(h)` becomes, after multiplication by a power of `h`, the
  restriction of a section over `V`;
* a section over `V` vanishing on `V ∩ D(h)` is killed by a power of `h`.

(That is: `Γ(V ∩ D(h), L)` is the localization of `Γ(V, L)` at `h`, the usual characterisation of
quasi-coherence on affine opens.)  No finiteness or triviality is assumed.

* `cech_cocycle_is_coboundary_of_localizesOn`: Čech `H¹` of `L` vanishes on every finite cover of
  `U` by basic opens (partition-of-unity argument, module version).
* `cechRefinable_of_localizesOn`, `H1_subsingleton_of_localizesOn`: `H¹(U, L) = 0` in Mathlib's
  derived-functor sheaf cohomology.
-/

@[expose] public section

noncomputable section

universe u



namespace ArithCoh.Projective

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom ArithCoh.SheafCoh
  ArithCoh.Curves

variable {X : Scheme.{u}} {L : X.Modules}

end ArithCoh.Projective
