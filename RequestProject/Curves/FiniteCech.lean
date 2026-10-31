module

public import RequestProject.Curves.H1Coker
public import RequestProject.SheafCohomology.Flasque
public import RequestProject.Curves.FiniteCechCore

/-!
# Round 4C (C5): the Čech complex of a finite cover computes sheaf `H⁰` and `H¹`

Let `F` be an abelian sheaf on a topological space `X`, `U` an open and `W : κ → Opens X` a
**finite** family of opens with `W i ≤ U` and `U ≤ ⨆ W i`.  We build the actual Čech cochain groups

  `C⁰ = ∏ᵢ F(Wᵢ)`,  `C¹ = ∏ᵢⱼ F(Wᵢ ∩ Wⱼ)`,  `C² = ∏ᵢⱼₖ F(Wᵢ ∩ Wⱼ ∩ Wₖ)`,

with the alternating differentials `(δ⁰b)ᵢⱼ = bⱼ - bᵢ`, `(δ¹c)ᵢⱼₖ = cᵢⱼ + cⱼₖ - cᵢₖ` (all
restricted), prove `δ¹ ∘ δ⁰ = 0`, and set `Ž¹ = ker δ¹`, `Ȟ⁰ = ker δ⁰`, `Ȟ¹ = Ž¹ ⧸ im δ⁰`.

Main results (Route A of the round, degrees 0 and 1):

* `cechH0_equiv_sections : F(U) ≃+ Ȟ⁰` (sheaf axiom) and `cechH0_equiv_sheafH0 : H⁰(U,F) ≃+ Ȟ⁰`;
* `cechH1_equiv_sheafH1`: **if `H¹(Wᵢ, F) = 0` for every `i`, then `Ȟ¹ ≃+ H¹(U, F)`.**

`H⁰`, `H¹` are Mathlib's derived-functor sheaf cohomology `Sheaf.H'`.  The proof is not
circular: embed `F` into an injective sheaf `I` with quotient `Q`; then
`H¹(U,F) = Q(U)/im I(U)` (`H1_equiv_coker_sections`).  A Čech cocycle of `F` becomes a coboundary
in the flasque sheaf `I` (`cechH1Trivial_of_injective`); the images in `Q` of the cobounding
sections glue to a section of `Q` over `U`.  This gives the map `Ȟ¹ → Q(U)/im I(U)`, which is shown
to be bijective using the hypothesis `H¹(Wᵢ, F) = 0` (local liftability `I(Wᵢ) → Q(Wᵢ)`).

Only the vanishing of `H¹` on the members `Wᵢ` is needed; nothing is assumed about intersections.
-/

