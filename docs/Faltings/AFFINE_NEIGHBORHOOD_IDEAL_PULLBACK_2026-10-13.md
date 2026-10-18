# Actual affine-neighborhood kernels and ideal pullback

RR target: the original `hVertical` increment in
`rr_of_three_local_insertion_rules_global`.

The new narrow modules preserve the native scheme section, germ and stalk maps:

- `ClosedImmersionAffineOpenStalkKernel` proves the closed-immersion stalk kernel is the germ image of the actual section kernel on any genuine affine neighborhood. The ambient surface need not be affine.
- `IdealSheafAffinePullbackKernel` identifies the original section kernel in a closed pullback on such a neighborhood and derives the literal ideal-sheaf comap section formula on its affine preimage.

These results address the precise local ideal-extension premise in the incoming `originalHorizontalVertical_stalkComapCompatibility` criterion. The remaining join is restriction/germ naturality and the already constructed equality of the original meeting point in the surface. The quotient by the two surface stalk ideals, its finite length and residue weights, and the actual arithmetic Euler-characteristic increment are separate downstream obligations.

The horizontal same-`arithmeticInsertion` determinant/Green norm comparison, canonical-area identification, and the global RR decomposition inputs are unchanged.

Validation: both new producers passed their bounded Lean checks. The two ordinary audit files report four declarations total, using only standard Lean axioms. No broad compatibility facade was changed or claimed checked.
