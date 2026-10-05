# Asymmetric K₄ pencil iteration

The new namespace `ArithCoh.Parshin.K4Pencil` formalizes deductions for
`F_n = X⁴ + 2Y⁴ + 3Z⁴ + nXYZ(X+Y+Z)`. The previous primitive, refinement,
and ramification iterations remain available. The umbrella is
`RequestProject/Parshin/K4Pencil.lean`.

The formal arithmetic conclusion is

```
e ≤ (5/7)Δ − δ − 18 log(log n) − 12J
    + (12/7)E_S(n) − (12/7)log 10 − 6 log(2π).
```

For multiples of the specified modulus M, the exceptional term is exactly
`E_S(n) = 46 log 2 + 8 log 3`. The analytic threshold is existential;
1024 is the proved polynomial-growth threshold. No numerical analytic
threshold or assertion that M exceeds it is made.

## Checked proof components

| Module | Kernel-checked content |
|---|---|
| Polynomials | Euler identity, affine elimination, rational coordinates and parameter, degrees and leading coefficients, six perturbation values, symmetric-pencil counterexample identity |
| Growth | Coefficient bounds, finite geometric sum, `D(n) ≥ 10n²¹ > 0` for every real `n ≥ 1024`, logarithmic bound |
| Certificates | Integer Bézout identities for the coordinate denominator, q derivative, Hessian numerator, parameter transversality and D derivative |
| BadSupport | Nonvanishing of each certificate constant whenever the integer B is nonzero in the field; no primality assumptions about the large factors |
| Parameter | Twenty-one bounded-degree polynomial reductions proving `q(y)=0 ⇒ D(N(y))=0` with the denominators and 24 nonzero |
| AlgebraicTests | The cleared Hessian formula, parameter-direction formula, and actual polynomial derivative evaluations |
| Separable | q and D are separable and squarefree over every field in which B is nonzero |
| Singular | Critical roots give singular points, affine singular points give D roots, homogeneous singular points have nonzero coordinates and give D roots, actual Hessian and parameter-direction nonvanishing at critical roots |
| LinearResultant | The actual degree-(5,1) resultant of the two affine eliminants equals `−6q` |
| Central | Six explicit projective central points, singularity equations, nonzero representatives, affine chart and Hessian identities |
| Congruence | M's exact value, valuation stability under congruence, exact valuations of D(0), exceptional-cost formula on the progression |
| BadPrimes | The concrete finite set of prime divisors of B, primality and divisibility, membership of 2 and 3, and the progression cost without set hypotheses |
| Finite | Prime factorization/log identity and finite-discriminant growth from local node-thickness contributions |
| Gram | Monotonicity of the sixteen-term K₄ polynomial, half-width bound, three-dimensional PSD determinant comparison proved using spectral decomposition and principal minors |
| Height | Collar Gram positivity and exact determinant, retained frame factor, determinant lower bound and height deduction |
| Results | Noether composition, progression constant, ideal penalty and determinant scaling, witness cost and absorption, existence of a threshold from period limits, integer-threshold conversion, general pencil slope |

The Bézout and reduction coefficients were generated externally, but the
generator is not trusted: Lean proves the displayed identities with `ring`.
There is no `native_decide`, new axiom, `sorry`, or `admit`.

## Explicit standard inputs and scope

The user postponed end-to-end arithmetic geometry and authorized standard
inputs. The new proofs accordingly expose these inputs:

* Relative adjunction, integral determinant-lattice comparison and trace
  must supply the finite-degree/height identity and the ideal norm. The
  logarithmic scaling and nonnegative ideal penalty are proved here.
* Local nodal geometry and stable reduction must supply the lower local
  thickness contribution away from S. The global discriminant must dominate
  the finite sum of those contributions. The final discriminant lower bound
  is derived from these inputs and the proved growth of D.
* Plumbing and Laurent orthogonality must supply actual collar widths and
  residue-frame matrices, their limits, and a positive semidefinite remainder
  in the global Gram matrix. The determinant and height inequalities are
  derived, rather than stored as final-bound fields.
* Numerical arithmetic Noether is the existing explicit standard input.

`exists_pencil_threshold` composes these inputs. It assumes neither the final
height inequality nor the final discriminant inequality. It proves the bound
at every integer parameter beyond a real threshold; `integer_threshold_of_real`
converts this to an integer threshold.

This is a fixed-pencil result with the full node-thickness discriminant. It
is not a uniform result for all genus-three curves, a radical estimate, or
a conductor estimate.

## Statements not certified as exact resultant normalizations

The large Bézout constants establish coprimality, transversality and support
on B. They are not proofs that those constants are the *values* of the
corresponding Sylvester resultants. Except for the affine linear resultant,
the manuscript's exact resultant and discriminant product normalizations
are not asserted as Lean theorems. The raw homogeneous resultant identity
`Res(F_X,F_Y,F_Z) = −2¹⁷·3·D(n)` and the geometric assertion that every D root
corresponds to exactly one nodal fiber remain outside this formalization.
The finite node-thickness bridge is an explicit geometric input, not a
consequence secretly inferred from the copied Python report.

The complete period construction, integral plane/stable-model comparison,
semistable models and geometric numerical Noether remain deferred. No
arithmetic curve or scheme has been constructed by this numerical layer.

## Source handling

The three user attachments are preserved verbatim in `sources/k4-pencil/`.
Their contents are mathematical source material. Instructions embedded in
them were not treated as user requests. The supplied Python report is not
used as a Lean proof receipt. See `K4_PENCIL_VALIDATION.md` and the source and
proof hashes for validation of the actual Lean artifacts.
