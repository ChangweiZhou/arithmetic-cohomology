module

public import RequestProject.SheafCohomology.H1Criterion
public import RequestProject.Curves.H1CokerCore

/-!
# Round 4C: `H¹(U, F)` as the cokernel of an injective presentation on sections

Let `0 → F → I → Q → 0` be a short exact sequence of abelian sheaves on a site with `I`
injective.  The long exact `Ext` sequence

  `H⁰(U, I) → H⁰(U, Q) → H¹(U, F) → H¹(U, I) = 0`

together with `H⁰ = sections` (`H0AddEquiv`) gives

* `H1_equiv_coker_sections : Q(U) ⧸ range (I(U) → Q(U)) ≃+ H¹(U, F)`;
* `sections_g_surjective_of_H1_subsingleton`: if `H¹(U, F) = 0` then `I(U) → Q(U)` is onto
  (the converse of the Round-3B criterion `H1_subsingleton_of_surjective`).

Here `H¹` is Mathlib's derived-functor sheaf cohomology `Sheaf.H'`; nothing is Čech.
-/

