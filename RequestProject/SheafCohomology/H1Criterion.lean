module

public import RequestProject.SheafCohomology.H0Sections
public import RequestProject.SheafCohomology.H1CriterionCore

/-!
# A criterion for the vanishing of `H¹(U, F)`

Let `0 → F → I → Q → 0` be a short exact sequence of abelian sheaves with `I` injective. If the
map on sections `I(U) → Q(U)` is surjective, then `H¹(U, F) = 0`. Here `H¹` is Mathlib's
derived-functor sheaf cohomology `F.H' 1 U = Ext¹(ℤ[U], F)`.

The proof uses the long exact `Ext` sequence (`Ext.covariant_sequence_exact₁`), the vanishing of
`Ext¹` into an injective object (`Ext.eq_zero_of_injective`), and `H⁰ = sections`
(`H0AddEquiv`, with naturality `H0AddEquiv_comp_mk₀`).
-/

