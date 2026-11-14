# Actual original adjunction nondegeneracy

This packet constructs point derivations through the original arithmetic
closed-immersion quotient, the genuine complex-fibre tensor pushout and actual
principal localization. The reverse restriction is also constructed, with values
on every original ambient section retained. All point scalar actions and scalar
towers are derived from the same genuine complex point.

`exists_actual_jacobian_minor_ne_zero` derives a nonzero cofactor of the ORIGINAL
equation Jacobian from the genuine rank-one coordinate differential basis.
The annihilator-injectivity premise of the linear-algebra lemma is proved
internally: nonzero fibre tangent vectors detect an actual original projective
coordinate, and every annihilating ambient tangent functional descends and extends
to the fibre. No Jacobian nondegeneracy or adjunction isomorphism is assumed.

`actual_adjunction_coordinate_ne_zero` applies the result to the SAME actual
adjunction derivation, retaining the quotient-first Euler sign `(-1)^a`.
`coordinateDifferentialBasis` supplies its rank-one basis from the actual Kähler
sheaf coordinate frame on every affine subopen of that frame domain.

The packet does not include AtlasData, AtlasExistence, AtlasTransition or
DerivativeAtlas. Their chart assembly, clean declaration audit and the eventual
unconditional derivative frame atlas remain separate gates. Global scheme sheaf
isomorphism/gluing also remains open. No general Mumford or DRR endpoint is claimed.

The imported handoff `AffineTensor` has one added official import:
`Mathlib.Combinatorics.Quiver.ReflQuiver`; this makes its used class projection
available explicitly. No shared Archimedean source file is modified. Exact
predecessor recompilation resolved the inherited cached declaration collisions.
