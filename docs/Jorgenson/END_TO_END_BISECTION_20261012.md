# Jorgenson end-to-end dependency bisection

The original source pins below remain the basis of this reverse map. The
subsequent [checked arbitrary-genus one-node milestone](FINITE_THETA_ONE_NODE_KERNEL_MILESTONE_20261012.md)
closes the analytic lattice/series cut described below; the geometric and
spectral cuts remain open.

## Pins and evidence classes

- Jorgenson branch: `6504e078a3965b8ad809fa7671128f17d0740c52`.
- Main mathematical boundary: `e182418fdeee90c39e0c5cd7981e7ca4bbab54b5`.
  Nine relevant Deligne/DRR sources were fetched at this commit and their
  Git blob hashes verified. They are unchanged from `d474142f`.
- Main subsequently advanced to `7d194a4901b205e50ee0c08da6b1312d79a20ecd`;
  the integration owner verified that its changes add a Green reciprocity
  audit and receipt, without changing these mathematical endpoints.
- Paper: supplied 2019 PDF, SHA256
  `4d5994f70df575f0b87a0a04cc2d96c7d07e45d84e04a669f755dff925c9c9b4`.

**Checked producer:** the branch's five-module integer-shear theta closure,
with nine standard-only axiom reports and two regression examples. Its
receipt is `verification/jorgenson-integer-shear-20261012/summary.json`.

**Conditional consumer:** existing code proves algebra after explicit
analytic/geometric premises. Such a consumer is not a producer of those
premises, regardless of whether the implication itself has compiled.

**Unvalidated candidate:** existing geometric/analytic drafts without a
matching accepted kernel receipt. The three new finite-lattice/one-node
producers now have the separate accepted six-module receipt linked above.

**Missing mathematical producer:** no construction establishes the specified
original-object input at the identified dependency cut. Adding a record
field or an implication assuming it would not close the cut.

## Theorem 3.13: the universal genus law

Reverse path:

```
actual a(g) = (1-g) a(0)
  <- adjacent-genus second differences + actual a(1)=0
  <- matched irreducible one-node limits of the actual identity in Theorem 1.2
  <- theta-norm limit + scalar determinant limit + spin determinant limit
  <- actual normalized plumbing family, spectral operators and uniform estimates
```

Main `Archimedean/DeligneConstant_Lemma2.lean:20-48` contains
`deligne_linear_of_diff`, the appropriate final algebraic consumer.
The same file's `DegenerationInput:54-61` instead assumes the stronger
all-node `diff_rel`, the elliptic value, and the sphere evaluation.
`deligne_factorization:65-75` consumes those fields.

**Minimal sufficient cut:** prove the one-node, adjacent-genus recurrence
for every genus, then use `deligne_linear_of_diff` directly. Proving all
simultaneous node counts is unnecessary for the final genus law. This is
a smaller proof route, not a weaker final theorem.

The first absent producers on its independent arms are:

1. Actual compact nonseparating plumbing, integral homology basis,
   A-normalized differentials, period comparison and spin-characteristic
   transport, with the one-node period expansion of Proposition 2.2.
2. Identification of the actual family with the now-checked arbitrary-genus
   transverse theta L1 bound and one-node/log-norm limit. The analytic series
   producer is proved from explicit Schur/coefficient hypotheses. Its
   geometric inputs remain missing. The exact Schur-block polarization factor
   in the zero-argument theta norm is now checked separately; identifying
   the geometric matrix and characteristics is still required. Other branch theta
   perturbation/log-metric drafts retain their earlier evidence status.
3. The matched scalar and spin relative determinant limits in Theorems
   3.11 and 3.12. The spin arm needs the actual family parametrix, uniform
   heat-trace bounds, and continuation/derivative convergence near zero;
   the vanishing limiting spin H0 hypothesis and absence of collapsing
   nonzero scalar eigenvalues must be established for the selected families.
4. The independent elliptic computation of Theorem 8.2: the actual flat
   torus spectrum/Kronecker limit, theta/eta normalization and small-eigenvalue
   comparison in Proposition 8.1. Do not assume `a1_eq_zero` or derive it
   circularly from the genus law being proved.
5. Theorem 1.2 itself must identify the *actual* Deligne/Mumford metric
   defect with the spectral/theta expression, including its residue and
   Serre-duality factors. Pure scalar definitions of `jorgensonAg` do not
   establish this original-object identification.

The explicit curve `y²=(x²-t)(1-x²)(4-x²)` is optional development scaffolding.
Its cut-integral and involution files currently prove algebra from scalar
premises; they do not construct the compact homology comparison. Completing
that single genus-two family would still leave the arbitrary-genus route.

The paper's recurrence uses irreducible nonseparating limits. The known
separating-node correction does not invalidate that restricted route.
The inverse-polarization remainder remains `O(1/T)`, not `O(|tau|)`.

## Theorem 6.3: the base constant

Reverse path:

```
actual a(0) = -24 zeta_R'(-1) + 1 - 2 log 2 - 2 log(2*pi)
  <- actual sphere spin/scalar comparison (Theorem 5.1) + scale laws
  <- sphere scalar zeta derivative (Proposition 6.1)
  <- actual spectrum n(n+1), multiplicity 2n+1, and analytic continuation
```

Main `DeligneConstant_Lemma1.lean:36-37` defines an expression in a free
real `ζd`. Main `DeligneConstant_Lemma3.lean:22-31` stores the conclusions
as `A0SpectralData.spectral_a0` and `remark6`; `a0_via_cAr` only rearranges
them. These are conditional consumers, not the sphere computation.

First missing producers are the identification of the actual anti-hyperbolic
P1 operator with its spherical-harmonic spectral enumeration, the derivative
at zero of the continued series `sum (2n+1)/(n(n+1))^s`, and the geometric
spin/scalar determinant comparison including its residue norm. Identifying
`ζd` with the actual Riemann-zeta derivative is also required.

Reuse the existing constructed zeta continuation/determinant scaling
machinery, especially `HeatConstructedZetaDeterminantScaling` and the
original-fibre spectral determinant. It does not already provide the sphere
enumeration or its special derivative value. P1 scheme/cohomology/residue
modules are algebraic inputs, not the analytic spectral evaluation.

## Theorems 7.3 and 7.4: Faltings versus Quillen

Shortest shared reverse path:

```
delta + 8 log(2*pi) = -6 c + a(g)             [Theorem 7.3]
  <- actual Q/theta, F/theta and F/Q metric relations
actual h_F = h_Q - c - 2 log(2*pi)           [Theorem 7.4]
  <- equality of curvature on Pic^(g-1) + one normalized fibre comparison
  <- actual determinant metrics, theta/Abel-Jacobi identification,
     residue insertion and Serre-duality norm normalizations
```

Main `DeligneConstant_Lemma3.lean:44-56` stores all three relations in
`MetricRelations`. The corresponding actual-looking metric record is
`DeligneConstantMetric_Lemma3.lean:34-46`, `QuillenFaltingsMetric`.
`faltings_delta_identity` and `faltings_delta_metric` are conditional
algebraic consumers. Neither constructs the metrics or their comparison.

First missing producers: the global Faltings determinant metric with its
canonical area and intrinsic residue normalization (paper Proposition 7.1),
the determinant/theta line identification and Quillen curvature theorem
(Theorem 7.2), and the one-fibre comparison accounting for both factors of
2*pi. Once these are real geometric statements, the existing scalar
consumer finishes Theorem 7.3; no new three-relation wrapper is needed.

Main e182 contains the repaired original Green reciprocity and
`Faltings.Calculus.originalGreen_fr_detInsertion_isometry`. This is useful
genuine original-Green/frame input. Its source explicitly leaves open the
canonical genus-g measure, intrinsic residue/tangent norm, theta descent,
and identification of its frame transition with the independent actual
`DRR.Divisor.arithmeticInsertion`. Reuse it with the Faltings owner rather
than duplicate its Green construction or silently drop those obligations.

## Theorem 9.2 and the DRR specialization

Reverse path:

```
actual Deligne isomorphism is an RR-metric isometry
  <- genuine Quillen defect formula for that map + fixed RR tensor/dual weights
  <- actual determinant/pairing/IC2 metrics and canonical line isomorphism
  <- universal genus law and base normalization, with conventions reconciled
```

Main `DeligneConstant_Lemma4.lean:41-50` stores the desired Quillen formula
in `DeligneQuillenData.quillen_id`. `riemann_roch_exact_isometry` and
`DeligneConstantMetric_Lemma2.deligne_exact_isometry_metric` are scalar
consumers. They are not proofs about the original line map.

For rank-one DRR, the precise existing cut is
`DRR/ArithmeticDRRIsometry_Lemma2.lean:68-69`,
`DeligneUniversalComparison I`. It asserts that the *composite*
Quillen-to-Arakelov norm defect of `I.mu` equals `I.NC.a_g`. A producer
must first realize `I` by the actual cohomological determinant, pairings,
metrics and canonical map. `totalDefect_constants` still assumes this cut.
`arithmeticDRR_exact_isometry` merely rescales by the observed defect and
cannot replace the missing geometric comparison.

Mandatory DRR constants are the actual universal composite defect, its
chosen genus/base value, and the Faltings/normalization correction. The
fibre-dependent Quillen/L2 anomaly alone must never be identified with a(g).
The full paper additionally requires general-rank E and the IC2 line;
the rank-one specialization alone does not finish Theorem 9.2.

The literal 2019 displays in Section 9 and the negative-sign scalar
`quillen_id` have an unresolved convention/sign mismatch. Keep it
provisional until actual tensor/dual metrics, norm versus squared norm,
the definition of a(g), and the line-map direction are aligned. Selecting
a sign solely because the final ring identity closes is not a proof.

## Smallest next proof and division of work

The arbitrary-finite-lattice Gaussian product, shift-uniform absolute theta
slice bound, one-normal-mode Fubini and twice-dominated-convergence limit
now pass in the six-module receipt linked above. Their proofs derive
convergence rather than assume it, removing the former analytic dimensional
restriction. The subsequent [finite-period coercivity producer](FINITE_PERIOD_COERCIVITY_MILESTONE_20261012.md)
also derives the eventual uniform bound from entrywise convergence to a
fixed coercive block. The subsequent [theta-polarization producer](FINITE_THETA_POLARIZATION_MILESTONE_20261012.md)
computes the actual finite Schur-block determinant and supplies the normalized
zero-argument logarithmic limit. Limiting positivity and geometric period
identification remain explicit inputs.

The subsequent [strict-positive coercivity producer](FINITE_POSITIVE_COERCIVITY_MILESTONE_20261012.md)
uses compactness to construct the limiting block’s numeric coercivity constant.
The [positive-determinant producer](FINITE_POSITIVE_DETERMINANT_MILESTONE_20261012.md)
also derives the limiting determinant sign from strict quadratic positivity,
without a spectral-decomposition import. The next geometric bridge is
positivity of the actual period block and the normalized plumbing/characteristic
comparison. A separate [pure-imaginary nonvanishing producer](FINITE_THETA_NONVANISHING_MILESTONE_20261012.md)
proves the limiting theta value is nonzero for zero-characteristic purely
imaginary coercive coefficients. Actual families and spin-characteristic
identification are still required. Coordinate the geometric family with
Wentworth rather than build two incompatible families. Reuse DRR's original operator/heat-zeta construction for the
spectral arms, Faltings's original Green/residue/insertion route for
Theorems 7.3/7.4, and Mumford's actual canonical line comparison for the
final geometric isomorphism. None of these downstream original-object
obligations is discharged by the newly checked theta identity.

## Minimal one-node limit, refined 2026-10-12 03:57 UTC

A second use of dominated convergence removes the need for a quantitative
normal-tail theorem: a fixed positive Gaussian dominates all normal slices,
each nonzero slice tends to zero as the Schur complement tends to infinity,
and the zero slice converges from its coefficient limits. The checked theorem
`ArithCoh.Jorgenson.ForwardThetaGaussian.finiteTheta_one_node_tendsto` implements this
argument for arbitrary transverse genus, including zero. It assumes explicit
coercivity of the actual exponential coefficients, a zero-mode shift equal
to zero, and coefficientwise convergence of that mode; it does not assume
theta convergence, absolute convergence, or the final genus recurrence.
Its first focused check stopped in a legacy Gaussian prerequisite; the
subsequent narrow repairs and final audit now pass. The actual marked compact
family, characteristic transport,
period identification and nonvanishing limit remain indispensable.

The genuine genus-one anchor is not already supplied by Mathlib's
`DedekindEta`: that source supplies its product, nonvanishing and derivatives.
The original paper's Section 8 still needs the small-twist eigenvalue
asymptotic (Proposition 8.1), the theta derivative/discriminant identity,
and the flat-torus spectral determinant evaluation by Kronecker's second
limit formula. The algebra after those producers is elementary, but their
absence cannot be filled by the assumed `a1_eq_zero` field.

## Build boundary, updated with the checked one-node milestone

The first explicit non-Parshin full-scope attempt admitted 2,300 roots.
Twenty-nine new compiler invocations passed before `FiniteChartGluing`
failed with `std::bad_alloc` under the 6,500 MiB cap; it was not a timeout
or a reported mathematical proof error. This is not a successful full build.
The first focused one-node attempt stopped in the older
`ForwardThetaGaussian` prerequisite. Subsequent small checks repaired those
prerequisites and validated all six modules. The standalone audit has 13
standard-only reports and three examples. These checked sources and their
exact receipts are now published; unrelated candidates remain unvalidated.

The current checking strategy is narrow import/declaration bisection, with
passing artifacts preserved. No repeat full-scope run is scheduled while
that strategy is in effect.

## Pinned source references

The historical map source-byte receipt is
[verification/jorgenson-gap-map-20261012/source-pins.json](../../verification/jorgenson-gap-map-20261012/source-pins.json).
It records the earlier checked boundary and failed diagnostics. The new
[one-node receipt](../../verification/jorgenson-finite-theta-one-node-20261012/summary.json)
supersedes its candidate status only for the six listed source hashes.

- [RequestProject/Archimedean/DeligneConstant_Lemma1.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e182418fdeee90c39e0c5cd7981e7ca4bbab54b5/RequestProject/Archimedean/DeligneConstant_Lemma1.lean)
- [RequestProject/Archimedean/DeligneConstant_Lemma2.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e182418fdeee90c39e0c5cd7981e7ca4bbab54b5/RequestProject/Archimedean/DeligneConstant_Lemma2.lean)
- [RequestProject/Archimedean/DeligneConstant_Lemma3.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e182418fdeee90c39e0c5cd7981e7ca4bbab54b5/RequestProject/Archimedean/DeligneConstant_Lemma3.lean)
- [RequestProject/Archimedean/DeligneConstant_Lemma4.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e182418fdeee90c39e0c5cd7981e7ca4bbab54b5/RequestProject/Archimedean/DeligneConstant_Lemma4.lean)
- [RequestProject/Archimedean/DeligneConstantMetric_Lemma2.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e182418fdeee90c39e0c5cd7981e7ca4bbab54b5/RequestProject/Archimedean/DeligneConstantMetric_Lemma2.lean)
- [RequestProject/Archimedean/DeligneConstantMetric_Lemma3.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e182418fdeee90c39e0c5cd7981e7ca4bbab54b5/RequestProject/Archimedean/DeligneConstantMetric_Lemma3.lean)
- [RequestProject/DRR/ArithmeticDRRIsometry_Lemma2.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e182418fdeee90c39e0c5cd7981e7ca4bbab54b5/RequestProject/DRR/ArithmeticDRRIsometry_Lemma2.lean)
- [RequestProject/DRR/ArithmeticDRRIsometry_Lemma3.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e182418fdeee90c39e0c5cd7981e7ca4bbab54b5/RequestProject/DRR/ArithmeticDRRIsometry_Lemma3.lean)
- [RequestProject/DRR/ArithmeticDRRIsometry_Lemma6.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e182418fdeee90c39e0c5cd7981e7ca4bbab54b5/RequestProject/DRR/ArithmeticDRRIsometry_Lemma6.lean)

## Literal elliptic Fourier-mode progress

The [flat-coordinate Fourier-mode producer](FLAT_TORUS_FOURIER_MODES_MILESTONE_20261012.md)
proves the real partial derivatives, integer periodicity and explicit
positive nonzero-frequency eigenvalues of the intended coordinate expression.
Its thirteen standard-only reports and two examples do not identify the
closed geometric Laplacian or evaluate its determinant. Quotient Fourier
basis comparison and graph-domain closure are the next narrow gates toward
the actual elliptic anchor.

The [quotient Fourier-basis bridge](FLAT_TORUS_FOURIER_BASIS_MILESTONE_20261012.md)
now identifies actual quotient monomials and their complete probability-Haar
L2 basis with those differential eigenmodes. Remaining gates include the
closed differential graph/domain, geometric metric and measure identification,
and the Kronecker determinant evaluation.

The [unbounded Hilbert diagonal graph producer](HILBERT_DIAGONAL_GRAPH_MILESTONE_20261012.md)
constructs the maximal coordinate graph and proves it is the closure of
finite eigenpair combinations. The next connection must identify the graph
of the actual finite trigonometric differential expression with that span;
this result alone does not postulate a geometric spectral identification.

The [finite trigonometric polynomial producer](FLAT_TORUS_TRIG_POLYNOMIAL_MILESTONE_20261012.md)
now proves the actual first and second partials and exact differential value
of every finite wave combination. It supplies the required concrete
finite-domain calculation; its quotient differential graph still needs
to be identified with the closed diagonal graph.

[Checked self-adjointness of the maximal real diagonal graph](HILBERT_DIAGONAL_SELFADJOINT_MILESTONE_20261012.md)
The real diagonal graph is now proved self-adjoint from its actual adjoint
relation and complete-basis expansions. This supplies the operator-theoretic
input once the actual torus differential graph has been identified.

[Checked actual quotient finite-polynomial differential values](FLAT_TORUS_DIFFERENTIAL_POLYNOMIAL_MILESTONE_20261012.md)
The actual quotient finite-polynomial differential value is now constructed
from real derivatives and proved continuous with the calculated coefficients.
Closing the span of these actual input-output pairs remains the next gate.

[Checked actual quotient differential graph closure](FLAT_TORUS_CLOSED_LAPLACIAN_MILESTONE_20261012.md)
The operator is now constructed from the closure of actual differentiated
quotient-polynomial pairs. Its full Fourier-coordinate graph, closedness,
dense domain and self-adjointness are proved. The full smooth-domain
comparison, complex-period metric and area, and Kronecker determinant remain open.

[Checked explicit elliptic coercivity and Fourier heat convergence](FLAT_TORUS_HEAT_SUMMABILITY_MILESTONE_20261012.md)
An explicit sum-of-squares coercivity bound now controls the computed
Fourier eigenvalues. The actual heat exponential series is summable at
every positive time, by domination by the checked lattice Gaussian.
The small-time coefficients and determinant evaluation remain open.

[Checked square-lattice Poisson reciprocity and reciprocal-time bound](FINITE_GAUSSIAN_POISSON_MILESTONE_20261012.md)
The actual two-dimensional isotropic lattice Gaussian now satisfies Poisson
reciprocity and an explicit C/s bound at small positive time. This supplies
the correct-dimensional majorant for the flat Fourier heat series; the
nonrectangular leading coefficient and determinant remain open.

[Checked actual Fourier heat reciprocal-time growth](FLAT_TORUS_HEAT_GROWTH_MILESTONE_20261012.md)
The actual elliptic Fourier heat sum now has an explicit C/t upper bound
for a concrete small-time interval, by the checked Poisson majorant.
This does not yet give the leading coefficient or the determinant.

[Checked actual complex-period coordinate metric](FLAT_TORUS_METRIC_COORDINATES_MILESTONE_20261012.md)
The actual complex-period coordinate map is now a proved continuous
real-linear equivalence, and its Euclidean pullback supplies the explicit
Gram matrix, determinant and inverse. Quotient and area identifications
remain open.

[Checked actual complex-period lattice quotient](FLAT_TORUS_COMPLEX_QUOTIENT_MILESTONE_20261012.md)
The continuous inverse-period coordinate map now has kernel exactly
Z+(a+i*b)Z, is surjective onto (R/Z)^2, and yields the actual additive
quotient equivalence. Topological, smooth and measure identification
remain separate.

[Checked actual square-Gaussian two-term expansion](SQUARE_GAUSSIAN_EXPANSION_MILESTONE_20261012.md)
The actual isotropic square-Gaussian sum now has proved leading term 1/s,
zero constant term and explicit O(s) remainder. Integer-frequency gap,
large-time exponential decay and Poisson produce this expansion. Geometric
normalization and the Kronecker constant remain open.

[Checked actual unit-square Fourier heat expansion](SQUARE_TORUS_HEAT_EXPANSION_MILESTONE_20261012.md)
The actual unit-square Fourier heat sum now has proved leading coefficient
1/(4*pi), zero constant coefficient and explicit O(t) remainder. This
supplies the actual two-term analytic expansion for that computed spectrum;
geometric comparison and Kronecker determinant evaluation remain open.

[Checked actual complex-period quotient homeomorphism](FLAT_TORUS_COMPLEX_HOMEOMORPH_MILESTONE_20261012.md)
The literal complex-period quotient is now homeomorphic to the actual
unit-torus Fourier carrier by the constructed coordinate map. Continuity
and openness are proved through actual quotient maps; smooth and area
normalization comparisons remain separate.

[Checked genuine circle derivative Fourier multipliers](CIRCLE_FOURIER_DERIVATIVE_MILESTONE_20261012.md)
Actual circle derivatives now have their proved first- and second-order
Fourier multipliers by integration by parts, including zero frequency.
This supplies an analytic bridge toward the full smooth-domain operator
comparison, with two-dimensional and geometric gates still open.

[Checked actual torus Fourier Fubini identities](FLAT_TORUS_FOURIER_FUBINI_MILESTONE_20261012.md)
Both coordinate-order Fubini identities now hold for the actual
probability-Haar torus Fourier coefficients. The actual measure-preserving
product identification and compact integrability are proved.

[Checked genuine torus partial derivative multipliers](FLAT_TORUS_FOURIER_DERIVATIVES_MILESTONE_20261012.md)
The exact Fourier multipliers for genuine first partial derivatives
are now proved on both actual quotient-torus coordinates, with no
spectral-identification premise and with zero frequency included.

[Checked uniquely named Fourier Haar instances](FLAT_TORUS_FOURIER_FUBINI_NAMES_MILESTONE_20261012.md)
The Fubini Haar instances now have explicit unique names, preserving the
proved identities while avoiding a public generated-name collision with
the actual closed-operator branch.

[Checked analytic and closed-operator joint import](FLAT_TORUS_ANALYTIC_CLOSED_IMPORT_MILESTONE_20261012.md)
The actual analytic Fourier derivative branch and the accepted closed
differential operator now pass a joint ordinary-import audit. Explicit
instance names repair the integration collision without mathematical
changes or modifications to the closed-operator predecessors.

[Checked actual second-derivative differential graph inclusion](FLAT_TORUS_SMOOTH_GRAPH_MILESTONE_20261012.md)
Actual continuous second-coordinate derivatives now produce the literal
Laplacian, its derived Fourier multiplier, and membership of its actual
L2 pair in the accepted closed graph. The derivative hypotheses are
ordinary real HasDerivAt equations; no spectral comparison is assumed.

[Checked genuine polynomial first and second derivative data](FLAT_TORUS_SMOOTH_POLYNOMIAL_MILESTONE_20261012.md)
Actual finite quotient polynomials now construct all continuous first
and second derivatives used by the coordinate Laplacian, and their
resulting differential values equal the existing literal polynomial
values. This supplies genuine smooth-domain approximation inputs.

[Checked actual C2 differential graph closure equality](FLAT_TORUS_SMOOTH_CLOSURE_MILESTONE_20261012.md)
The full actual C2 coordinate differential graph now has exactly the
accepted self-adjoint operator graph as its closure. Both components are
approximated by genuine differentiated finite quotient polynomials.
Complex-quotient smooth atlas/area and determinant normalization remain
separate geometric and analytic endpoints.

[Checked actual Euclidean period-coordinate area transport](FLAT_TORUS_AREA_COORDINATES_MILESTONE_20261012.md)
The literal complex-period coordinate map now has its actual Euclidean
area pushforward proved, with determinant b and density |b^{-1}|.
This makes the required geometric normalization explicit.

[Checked actual unit-cell projection to Fourier Haar measure](FLAT_TORUS_CELL_MEASURE_MILESTONE_20261012.md)
The actual Euclidean unit-cell quotient projection is now proved
measure-preserving for precisely the probability-Haar measure used by
the complete Fourier basis. The geometric normalization is constructed
from the original quotient map.

[Checked actual normalized complex-period quotient area](FLAT_TORUS_PERIOD_CELL_MILESTONE_20261012.md)
The actual normalized Euclidean period-cell measure now descends to the
original complex-period quotient and is carried exactly to probability
Haar by its constructed homeomorphism. This removes the measure
identification premise; L2 and geometric differential transfer remain next.

[Checked genuine L2 measurable-equivalence unitary](LP_MEASURE_EQUIV_MILESTONE_20261012.md)
A genuine L2 pullback unitary is now constructed from any proved measure-preserving measurable equivalence, with inverse and surjectivity derived on actual representatives.

[Checked actual complex-period geometric L2 unitary](FLAT_TORUS_COMPLEX_L2_MILESTONE_20261012.md)
The actual normalized geometric-area L2 space on the original complex-period quotient is now unitarily identified with Fourier L2 by its constructed homeomorphism. Literal representatives and norm preservation are proved.

[Checked actual complex-cover C2 differential transfer](FLAT_TORUS_COMPLEX_C2_MILESTONE_20261012.md)
Ordinary first and second derivatives on the original complex covering plane now produce the actual coordinate C2 data, with a proved literal inverse-Gram Laplacian identity. The raw Euclidean metric and normalized L2 area are recorded separately.

[Checked original continuous representatives and geometric area mass](FLAT_TORUS_COMPLEX_L2_CONTINUOUS_MILESTONE_20261012.md)
Actual compactness and total normalized geometric-area mass are proved for the complex quotient. Its unitary now identifies every original continuous function with its literal Fourier-coordinate L2 representative.

[Checked actual constant kernel and zero multiplicity](FLAT_TORUS_ZERO_MODE_MILESTONE_20261012.md)
The actual closed differential operator has precisely the constant kernel, and the complete computed spectral enumeration has zero multiplicity one.

[Checked inverse original-cover C2 derivative construction](FLAT_TORUS_COMPLEX_C2_INVERSE_MILESTONE_20261012.md)
The reverse original-cover derivative construction now passes: actual torus C2 data produce ordinary derivatives on the complex covering plane, with inverse continuous-function maps and the literal differential identity.

[Checked actual original-complex C2 graph closure](FLAT_TORUS_COMPLEX_GRAPH_MILESTONE_20261012.md)
The actual original-complex C2 differential graph now has exactly the proved geometric-unitary image of the coordinate closed operator graph as its closure. Both function and differential components use the actual normalized Euclidean quotient area.

[Checked actual geometric Fourier basis and spectral equations](FLAT_TORUS_COMPLEX_SPECTRUM_MILESTONE_20261012.md)
The actual geometric L2 space now has its complete Fourier Hilbert basis, and the closure of the original-complex C2 differential graph is characterized by the computed eigenvalue equations.

[Checked original-complex closed self-adjoint differential operator](FLAT_TORUS_COMPLEX_CLOSED_MILESTONE_20261012.md)
The original-complex differential operator is now constructed from the actual C2 graph. Its exact graph, closedness, dense domain, Fourier representation and self-adjointness are proved on the actual normalized Euclidean quotient L2 space.

[Checked actual scalar zeta removable formula at zero](RIEMANN_ZETA_ZERO_REGULARIZATION_MILESTONE_20261012.md)
The actual Riemann zeta function now has a proved removable formula at zero and an explicit completed finite value. This is a scalar analytic prerequisite for the future Kronecker calculation, not yet the torus spectral zeta or determinant.

[Checked narrow scalar heat and zeta interface extraction](HEAT_ZETA_INTERFACE_MILESTONE_20261012.md)
The generic scalar heat/zeta interface is now checked in a one-module closure, with exact unchanged-proof-body provenance and no imports of the unrelated geometric frontier.

[Checked actual torus spectral control and square Mellin inputs](FLAT_TORUS_ZETA_INPUTS_MILESTONE_20261012.md)
The actual torus now supplies every spectral-control field, and the actual square Poisson expansion supplies the complete two-term Mellin input with constant coefficient zero and exact zero multiplicity one. The determinant anchor remains downstream.

[Checked narrow heat-to-spectral-counting proof extraction](HEAT_SPECTRAL_COUNTING_MILESTONE_20261012.md)
The existing generic heat-to-counting proofs now pass in a two-module closure with exact unchanged-body provenance. Finite bounded spectral intervals and the quantitative counting bound are derived from heat control.

[Checked narrow positive spectral gap and heat decay](HEAT_SPECTRAL_GAP_MILESTONE_20261012.md)
The narrow unchanged-body spectral-gap and exponential-decay producers now pass. The positive gap and whole positive-heat tail bound follow from spectral heat control, rather than additional spectral hypotheses.

[Checked narrow regularized heat Mellin remainder](HEAT_MELLIN_REMAINDER_MILESTONE_20261012.md)
The narrow regularized heat remainder now has a genuine convergent and holomorphic Mellin transform across zero, with all four audit reports checked. The actual square-torus spectral-zeta evaluation remains open.

[Checked actual square theta functional-equation data](SQUARE_THETA_FE_PAIR_MILESTONE_20261012.md)
The actual square Gaussian theta sum now supplies the full analytic functional-equation data: continuity, rapid decay, Poisson reciprocity and both computed constant terms. No determinant value is assumed.

[Checked narrow positive heat Mellin convergence](HEAT_POSITIVE_MELLIN_CONVERGENCE_MILESTONE_20261012.md)
The positive heat trace now has a checked Mellin integral on Re(s)>1 in a five-module closure. Its small-time and large-time bounds are derived, while Dirichlet interchange remains a separate producer.

[Checked actual square completed Mellin function](SQUARE_THETA_COMPLETED_MELLIN_MILESTONE_20261012.md)
The actual square completed Mellin function now has an entire regular part, its functional equation, both residues and a proved finite-part limit. That finite part remains an actual integral to evaluate.

[Checked positive spectral inverse-power summability](HEAT_POSITIVE_DIRICHLET_SUMMABILITY_MILESTONE_20261012.md)
Positive inverse-power summability for p>1 is now derived from the genuine heat integral by finite-sum bounds. It is not supplied as an analytic hypothesis.

[Checked actual square Mellin zeta regularization](SQUARE_ZETA_REGULARIZATION_MILESTONE_20261012.md)
The square Mellin zeta regularization is now constructed explicitly, with value -1 at zero and complex differentiability away from1. Identification with the positive spectral Dirichlet series and its determinant evaluation remain separate checks.

[Checked positive spectral Mellin Dirichlet identity](HEAT_MELLIN_DIRICHLET_MILESTONE_20261012.md)
The positive heat Mellin transform now equals Gamma(s) times the absolutely convergent positive spectral Dirichlet series on Re(s)>1, with the summability and interchange hypotheses derived.

[Checked actual square spectral zeta Dirichlet identity](SQUARE_SPECTRAL_ZETA_DIRICHLET_MILESTONE_20261012.md)
The explicit square zeta function now agrees with the actual positive Fourier spectral Dirichlet sum on Re(s)>1, completing the analytic continuation construction for that computed spectrum. The eta/Kronecker evaluation and paper-level geometric identifications remain open.
