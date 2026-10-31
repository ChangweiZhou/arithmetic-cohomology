module

public import RequestProject.SheafCohomology.H1Criterion
public import RequestProject.SheafCohomology.CechCriterionCore

/-!
# Local Čech condition ⇒ `H¹(U, F) = 0` (sheaves on a topological space)

For an abelian sheaf `F` on a topological space `X` and an open `U`, we say `F` is
*Čech-refinable on `U`* if every open cover of `U` can be refined by a cover `{W_k}` of `U` on
which every Čech 1-cocycle of `F` is a coboundary (`CechRefinable`).

Main result, `H1_subsingleton_of_cechRefinable`: if `F` is Čech-refinable on `U`, then
`H¹(U, F) = 0` in Mathlib's derived-functor sheaf cohomology.

Proof. Embed `F` into an injective sheaf `I` with cokernel `Q`. By `H1_subsingleton_of_surjective`
it is enough to show that `I(U) → Q(U)` is onto. Take `q ∈ Q(U)`. It lifts locally, since
`I → Q` is an epimorphism of sheaves and hence locally surjective. Refine the cover. The
differences of the local lifts form a Čech 1-cocycle of `F`; it is a coboundary, so the lifts
can be corrected to agree on overlaps. They then glue in `I`, and the glued section maps to `q`.
-/

