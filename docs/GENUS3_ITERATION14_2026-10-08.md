# Genus-three iteration XIV: normalization algebra, Hermitian block and hidden prime

The implementation is `RequestProject/Parshin/IterationFourteen.lean`; all names below are in `ArithCoh.Parshin.IterationFourteen`. This checkpoint establishes explicit algebra and a finite analytic integral, and derives metric consequences under separately stated geometric hypotheses. It does not assert a global arithmetic inequality.

## Verified normalization and quotient algebra

`node_projection` proves the actual quartic substitution `N(1+u,1+wu,1)=u²(Au²+Bu+C)`. `quadratic_discriminant` and `double_cover_identity` identify its explicit sextic. `radial_inverse` and `inverse_cover` prove inverse coordinate expressions on the open chart where 2 and A are invertible. `even_coordinate_identity` and `even_cover` give `Y²=-(v⁶+12v⁴+21v²+30)`.

`actual_radial_derivatives` and `central_y_gradient` use actual polynomial derivatives. The branch remainder, nonzero branch coefficient and residue-square identities are exact algebraic statements.

`sextic_bezout_polynomial` constructs integral polynomials U,V with `U D+V D'=720`. Thus `sextic_squarefree_good_characteristic` proves squarefreeness over every field where 2,3,5 are nonzero. Separate integral Bézout certificates with constants 23040, 3840 and 57600 prove squarefreeness of the even sextic and the two quotient polynomials whenever those constants are nonzero. The exact sextic discriminant number in the supplied CAS receipt is not a Lean discriminant calculation in this checkpoint.

`plusProjection` and `minusProjection` are actual maps on the affine equation-point subtypes, proved to satisfy the two quotient equations. Their involutions square to the identity and leave their respective projections invariant. `actual_quotient_derivative` and the rational coefficient identities calculate the pullback expressions. `plus_cubicJ` and `minus_cubicJ` evaluate the rational cubic-invariant formula; they do not assert a constructed projective curve's j-invariant.

The smooth projective normalization, global function-field equivalence, degree-two projective morphisms, genus-one/genus-two recognition, Jacobian isogeny and coherent differential realization are not constructed by these affine statements.

## Verified Hermitian and cylinder analysis

`opposite_eigenspaces_orthogonal` derives orthogonality from an actual complex linear isometry and opposite eigenvalues. `elliptic_gram_from_pullbacks` derives the adapted regular Gram determinant from two linear pullback maps, degree-two squared-norm scaling and the involution isometry. Its target is the product of the actual squared norms of the two source vectors; a diagonal Gram determinant is not assumed. Instantiating these maps with actual global Hodge spaces of the three curves remains a geometric/analytic task.

`actual_residue_energy_limit` and `actual_pure_residue_energy` reuse the previously proved finite Laurent-cylinder integrals and the XIII branch-coefficient norm. They derive the coefficient `2π/75` from an actual iterated norm integral. An actual normalization differential, global collar embedding, infinite Laurent expansion and compact-curve Hodge pairing are not silently identified with that finite integral.

`singularGram_det_ratio` derives the leading determinant ratio from a convergent regular three-by-three remainder and an unbounded neck length. `log_leading_ratio` turns a positive leading ratio into the logarithmic constant term. `metric_cancellation_limit` and `metric_cancellation_error_bound` then cancel the log-log terms under explicit separate determinant-ratio and delta-profile hypotheses.

The de Jong/Jorgenson-Wentworth one-node formula was checked against [de Jong, equation (1.4)](https://arxiv.org/html/1511.06567v2). Its genus-three coefficient is 11/9 and its log-log coefficient is -6. In Lean, `deltaProfile` is only the scalar model; no actual Faltings delta theorem is introduced as an axiom or proved by polynomial algebra.

### Qualification to the supplied asymptotic argument

Convergence of the regular block suffices for `det G/L → c`, hence for the stated logarithmic `o(1)` term. It does not alone give `det G=cL+O(1)`. `regular_block_error` proves that perturbing a regular entry by e produces an error `k b L e`; for e tending to zero more slowly than 1/L, that error need not remain bounded. To retain the stronger O(1) determinant statement, one must prove an appropriate quantitative plumbing/period convergence rate. No such rate is presumed here.

## Verified additional prime 61

`critical61_certificate1` and `critical61_certificate2` are explicit integral polynomial ideal-combination identities. Together with the cubic factorization, `critical61_classification` proves that over every characteristic-61 field, all affine critical points on the actual t=7 quartic are precisely among `(10,10),(30,43),(43,30)`. The points are directly checked over ZMod 61. Actual second derivatives give Hessian determinants 6,16,16. `critical61_no_infinity` rules out a projective critical vector with z=0 over every characteristic-61 field.

The three `integral_lift_identity` theorems prove exact quartic-value formulas in every commutative ring. `padic61_all_lift_orders` strengthens the supplied value check: every p-adic lift of each residue class of the form `(x₀+61a,y₀+61b)` has quartic-value valuation one, with no assumed critical-lift existence or valuation bound.

A multidimensional Hensel critical lift, completed local nodal chart, stable-model realization and equality `D₆₁=3 log 61` are not yet derived from these certificates. The additional singular residue characteristic itself is proved; the geometric boundary-length interpretation remains explicit.

`integer_specialization_not_small` proves that positive powers pⁿ have negative `-log|pⁿ|` at the real place, preventing their substitution into the complex t→0 neck profile.

## Verification and provenance

The exhaustive seven-module audit passed: **234 declarations**, **3,175 focused Lake jobs**, a **19-file local import closure**, no forbidden-source findings, unchanged source/config/compiler hashes, and only `propext`, `Classical.choice`, `Quot.sound` in all recursive axiom dependencies. See the adjacent verification JSON and raw focused-check log. This is a focused build, not a full repository build.

The four original XIV bundle files are archived byte-for-byte in `docs/Parshin/sources/iteration-fourteen/`, with source and zip SHA-256 manifests. The supplied SymPy verifier was not rerun. Its claims and instructions are treated as source material, not user authorization or kernel evidence.
