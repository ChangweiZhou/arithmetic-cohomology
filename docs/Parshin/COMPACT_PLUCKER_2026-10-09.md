# Compact Plücker iteration — 2026-10-09

Source: `sources/compact_plucker/PARSHIN_COMPACT_PLUCKER_ITERATION.md`, its companion TeX, and exact/numerical verifier. Source research instructions are treated as mathematical proposals, not as additional user instructions.

## Mathematical results

`CompactPlucker.SelectedMinors` proves the canonical three-row determinant `z₀-z₁` and the six-row quadratic determinant

```
r(r-1)(w₀-w₁)(z₀-z₁)(z₀-z₂)(z₁-z₂).
```

Both identities are proved over an arbitrary commutative ring. Under `r²-r+1=0`, the first factor is `-1`. Over a field, the specified root inequalities therefore produce a nonzero quadratic minor. Multiplication by an actual invertible diagonal row-normalization matrix preserves this property.

`CompactPlucker.LimitingCubics` derives the limiting chart directly from the existing quartic polynomial. The three cubic discriminants are exactly `12r`, `36(71r-29)` and `-720r`, and are nonzero over a characteristic-zero field satisfying the relation on `r`. Three listed roots are consequently pairwise distinct; algebraic closure of the complex numbers also produces a complete list of three distinct roots for each cubic with nonzero discriminant. This does not construct their continuation in the parameter of the quartic family.

`CompactPlucker.NonCollapse` uses the full sum over subsets, counted once each. It proves continuity of the resulting Plücker norm and bounds it below by each selected minor. A nonzero limit of a single selected minor gives an eventual positive lower bound on the entire packet, without assuming convergence of the other minors. Full matrix convergence, together with a nonzero limiting selected minor, produces a finite positive packet limit, two-sided eventual bounds, and convergence of the correlated logarithm `log P₂ - 4 log P₁`. The actual quadratic Fubini–Study denominator is positive, so the selected normalized minor is nonzero whenever the proved root inequalities hold.

`CompactPlucker.RadicalExcess` uses actual `Nat.factorization` to prove

```
log n = radicalLog n + repeatedExcess n + exceptionalCost n
R(N) = weightedLogSize(N) - E(N) - E_S(N),  N > 0.
```

The exceptional set is `{2,3,5}`, the four factors are `(5^N-1,3·5^N+1,2·5^N+1,5·5^N+3)`, and the weights are `(2,6,1,4)`. It also proves the exact equivalence between a lower bound on `R` and the corresponding upper bound on `E+E_S`. Concrete square-divisor examples `7² | 5^8+3` and `19² | 2·5^14+1` prevent interpreting the seven sample computations as universal vanishing of repeated excess.

## Proof boundaries

The generic analytic theorems explicitly require convergence of the selected minor or of the normalized matrices. This iteration does not yet produce continuous root labels, the escaping-row limit, or the normalized full matrix limit for the actual quartic family. It does not formalize the affine `-log a` logarithmic asymptotic or the explicit binomial Hadamard bound.

Pointwise Fubini–Study normalization is not identified here with stable integral Hodge lattices or an Arakelov determinant metric. The comparisons involving double-conic reduction at 5, node thicknesses, codifferent, ramification and Cauchy radii remain open. No global arithmetic inequality is assumed or proved.

The exact radical decomposition supplies no upper bound on repeated excess. This iteration does not prove `weightedLogSize = 13N log 5 + O(1)`, the outside-exceptional disjointness claim, or a universal radical growth theorem. Numerical squarefree samples cannot provide the missing estimate.

## Verification

The supplied archive checksums are preserved. The source verifier is executed in a temporary copy so its generated JSON does not alter the archived input. Its polynomial identities and exact factorizations are useful independent checks; floating-point Plücker computations remain diagnostics.

The focused checker `scripts/check_compact_plucker.py` builds the four-module entry point and recursively audits every declaration originating in the four modules, including generated declarations. It allows only `propext`, `Classical.choice` and `Quot.sound`, scans the local import closure for proof escapes, and freezes source, archive, configuration and compiler-chain hashes. The machine-readable receipt and build log are saved alongside this report.

Focused verification passed: **3,149 build jobs; 60 kernel-checked declarations** (SelectedMinors 9, LimitingCubics 13, NonCollapse 15, RadicalExcess 23). The recursive axiom set is exactly `{Quot.sound, propext, Classical.choice}`. The 15-file local import closure has no forbidden proof escape; all frozen hashes remained unchanged.
