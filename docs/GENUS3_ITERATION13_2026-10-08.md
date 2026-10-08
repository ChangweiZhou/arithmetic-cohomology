# Genus-three iteration XIII: coefficient differential and a transverse critical point

This checkpoint formalizes the algebra of the supplied six-parameter slice and explicit nodal quartic. It constructs actual p-adic critical points rather than assuming a Hensel lift. It does not yet construct a stable curve, an étale moduli map, a completed nodal chart, or a Hodge/Quillen metric.

## Verified statements

All names below are in `ArithCoh.Parshin.IterationThirteen`; the entry point is `RequestProject/Parshin/IterationThirteen.lean`.

- `coefficientDifferential_det` proves the actual coefficient matrix of the nine Fermat gradient directions and six mixed monomials has determinant `4^9`. `differentialEquiv` is a linear equivalence from fifteen rational coordinates to the full homogeneous-quartic space. `differential_split` identifies the orbit and slice summands; `orbitDirection_surjective` reaches the actual degree-four Jacobian ideal intersection. These use actual multivariate-polynomial derivatives and coefficients.
- `actual_partials` and `critical_classification` prove that the nonzero homogeneous critical vectors of `X^4+Y^4+Z^4-XYZ(X+Y+Z)` have equal coordinates over every field in which 2, 3 and 5 are nonzero. `critical_classification_prime` and `reduction_critical_classification` apply uniformly in every residue field of characteristic at least seven, including algebraic extensions. This is a universal argument, not a finite-prime test table.
- `actual_hessian` differentiates the actual polynomial twice. `nodeHessian_det` is 75. `node_expansion`, `diagonal_critical`, `critical_value_identity` and `critical_taylor` are exact identities for the smoothing `N+tX^2Y^2`. The integral adapted frame `(Z,X-Z,Y-Z)` has determinant one.
- `hensel_critical_value` constructs a root `q≡1` and a unit `U≡1` in any Henselian local ring with 2 and 5 units and `t` in its maximal ideal: the actual two affine partials vanish at `(q,q,1)` and the actual quartic value is `tU`. `hensel_critical_uniformizer_order` obtains its DVR valuation for `t=π^n`.
- `provedPadicHenselian` discharges the Henselian premise for the actual p-adic integer ring using mathlib's proved convergent Newton iteration. Consequently `padic_critical_order` constructs the critical point for every rational prime `p≥7` and every `n≥1`, and proves that the actual quartic critical value at `t=p^n` has valuation exactly `n`. The statement does not assume a critical point or the desired valuation.
- `smoothing_in_slice` and `node_in_slice` are literal equalities with the existing `FermatQuarticSlice.family`, at parameters `(t,0,0,-1,-1,-1)`.
- `actual_tangent_trace` and `actual_tangent_gradient_coefficient` compute the first coefficient of the actual gradient along the tangent line. Under `w^2=-3`, `branchCoefficient_formula`, `branchCoefficient_square` and `branchCoefficient_normSq` prove the rational expression is `w/15`, its square is `-1/75`, and its complex norm square is `1/75`.

## Boundaries of this checkpoint

The linear equivalence is the concrete tangent calculation needed for an étale/dominance argument. A scheme-level coefficient map, its differential, the étale criterion and the moduli-stack morphism are not constructed here. Thus dominance is not reported as a Lean theorem.

The all-field gradient classification and nondegenerate Hessian are proved. Projective-scheme singularity recognition, the ordinary-node theorem, Bézout irreducibility, adjunction, stability and genus are not yet connected to this polynomial in Lean.

The p-adic critical-value valuation is proved in the actual p-adic ring. Identifying it with the stable boundary length requires the completed local `UV=t×unit` chart and its geometric realization. The unit valuation proof alone is not a proof of stable discriminant length or of a global discriminant formula.

The adapted integral matrix and tangent-jet expression are proved. They have not been identified with a basis of the relative dualizing sheaf or an actual differential's Laurent residue on the normalization. Hodge pairings, plumbing asymptotics, integral indices, Noether/Quillen comparisons and any global arithmetic inequality remain outside this checkpoint.

No conclusion on all of M_3, and no propagation of arithmetic inequalities from dominance, is claimed.

## Reproduction and provenance

The supplied handoff, Python verifier and CAS receipt are archived unchanged in `docs/Parshin/sources/iteration-thirteen/`, with SHA-256 provenance. The supplied SymPy verifier was not rerun; its receipt is source material, not Lean evidence.

The exhaustive audit imports all seven implementation modules and checks every public, private and generated declaration, then recursively traverses their axiom dependencies. Allowed axioms are only `propext`, `Classical.choice` and `Quot.sound`. The focused source/config/compiler freeze and source guard are recorded in `GENUS3_ITERATION13_2026-10-08.verification.json`; raw build output is in the adjacent `.focused-check.txt` file. No full-repository build is claimed.

Audit result: **169 declarations across seven implementation modules**, **3,143 focused Lake jobs**, eleven local source files in the import closure, no forbidden-source findings and no changed frozen inputs. Every recursively encountered axiom is one of the three standard axioms above.
