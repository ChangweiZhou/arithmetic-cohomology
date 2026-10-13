module

public import RequestProject.SheafCohomology.CechCriterion
public import RequestProject.SheafCohomology.SchemeCechCore
public import RequestProject.SheafCohomology.AffineCech

/-!
# `H¹` vanishes on affine opens for sheaves locally isomorphic to `𝒪`

Let `U` be an affine open of a scheme `X`. Let `F` be an abelian sheaf on `X` whose restriction
to the opens contained in `U` is identified with the structure sheaf, compatibly with
restrictions (for example a line bundle trivialised on `U`). Then:

* `cechRefinable_of_trivialOn_affine`: `F` is Čech-refinable on `U`. Any open cover of `U` is
  refined by a finite cover by basic opens `D(f_k)`, and on such a cover Čech `H¹` vanishes by
  `affine_cech_cocycle_is_coboundary`.
* `H1_subsingleton_of_trivialOn_affine`: consequently `H¹(U, F) = 0` in Mathlib's
  derived-functor sheaf cohomology.
-/

