import RequestProject.Faltings.RRToHodgeNsmul
import RequestProject.Faltings.RRToHodgeCoeff
import RequestProject.Faltings.RRToHodgeIdentity
import RequestProject.Faltings.RRToHodgeIndex
import RequestProject.Faltings.RRToHodgeCanonical

/-!
# Faltings 1984, Theorem 4(c): reverse implication from RR to Hodge

Thin assembly module.  The 356-line monolith was split (divide-and-rule)
into five verified modules:

- `RRToHodgeNsmul.lean`: `pair_nsmul_right`, `pair_nsmul_left`,
  `rrQuadratic_translate_nsmul`
- `RRToHodgeCoeff.lean`: `quadraticCoeff_nonpos_of_linear_upper`,
  `quadraticCoeff_zero_of_linear_abs_bound`
- `RRToHodgeIdentity.lean`: `hodge_height_identity_of_rr_theta`
- `RRToHodgeIndex.lean`: `hodge_index_nonpos_of_rr_theta`,
  `hodge_index_nonpos_of_vertical_orthogonal_decomposition`
- `RRToHodgeCanonical.lean`: `canonical_section_bound_of_hodge`,
  `canonical_section_bound_of_rr_theta`

This module imports all five, so downstream importers of
`RequestProject.Faltings.RRToHodgeReverse` see exactly the same public
theorem names.  The only change from the original monolith is that the
former `private` helpers (`pair_nsmul_*`, `quadraticCoeff_*`) are now
public — no semantic change.

The geometric proof on printed p.409 evaluates the metrized
determinant/theta comparison on E + nD, with deg(E) = g-1 and D
perpendicular to the fibre components.  Riemann--Roch gives the
coefficient of n^2 in chi(E+nD) as (D,D)/2.  The theta height has
quadratic coefficient the Neron--Tate height.  Thus (D,D) = -2 [K:Q] * h_NT(D).
-/
