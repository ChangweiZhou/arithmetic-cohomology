# Iteration XVI: actual local ideal extension

This extends the published fixed-parameter checkpoint `c32d258` for the
quartic at parameter 10031. It supplies a concrete local algebra step that
was absent from the original finite valuation certificates.

For every one of the fourteen listed residual points, let
`R = MvPolynomial (Fin 2) ℤ`, let `F` be the actual translated chart equation,
and let `J` be the kernel of its point residue evaluation to `ZMod p`.
The residue evaluation is proved surjective, so `J` is an actual maximal
ideal. Evaluation at the origin modulo `p²` sends `J` into the principal
ideal `(p)`, whose square is zero, while the actual value of `F` modulo
`p²` is nonzero. Thus `F ∈ J` and `F ∉ J²`.

The localization step is also proved, rather than inferred from global
nonmembership: every polynomial outside `J` evaluates to a unit modulo
`p²`. The localization membership criterion and cancellation by these
units show that in `R_J = Localization.AtPrime J`,

```
algebraMap R R_J F ∈ maximalIdeal R_J
algebraMap R R_J F ∉ (maximalIdeal R_J)^2
```

## Exact source and theorem names

- `RequestProject/Parshin/IterationSixteen/IdealSquareObstruction.lean`:
  `nodePointIdeal_maximal`, `shifted_equation_mem_point`,
  `shifted_equation_not_point_square`.
- `RequestProject/Parshin/IterationSixteen/LocalizedNodeCotangent.lean`:
  `node_jet_unit_off_point`, `node_point_square_jet_zero`,
  `localized_equation_mem_maximal`,
  `localized_equation_not_maximal_square`,
  `localized_equation_cotangent_certificate`.

All these names are in `ArithCoh.Parshin.IterationSixteen`; the node index
is the only explicit input to the final certificate. The primes, point
coordinates, actual equation, residue maps and localization are constructed.
No premise states a regularity or cotangent conclusion.

This proves the nonzero cotangent class of the actual equation in the
actual localized ambient ring. It does not yet prove the regularity and
dimension of its geometric hypersurface quotient, construct the projective
stable arithmetic scheme, identify the node ledger with an arithmetic
boundary degree, or realize global Hodge/Quillen comparisons. Those require
additional geometric theorems.

## Verification

The separate `LocalIdealAudit.lean` checks every declaration of the two
extension modules and traverses its recursive axiom dependencies. The raw
focused build log and SHA-frozen verification receipt are saved alongside
this note. The only permitted axioms are `propext`, `Classical.choice` and
`Quot.sound`. The historical receipt for `c32d258` is preserved.

Result: 25 declarations audited, 3,169 focused build jobs passed, 26 local
source files in the frozen import closure, no forbidden source tokens,
and all frozen source/configuration/compiler inputs unchanged.
