# Genus-three iteration XV: critical-locus certificates and three-patch estimates

The entry point is `RequestProject/Parshin/IterationFifteen.lean`; all names below are in `ArithCoh.Parshin.IterationFifteen`. Seven proof modules integrate the reusable parts of the supplied iteration into the actual quartic pencil from XIII/XIV. The resulting arithmetic estimate remains conditional on separately stated geometric and metric inputs.

## Actual quartic and parameter obstruction

The quartic is `IterationThirteen.smoothing t x y z`, namely

\[
F_t=X^4+Y^4+Z^4-XYZ(X+Y+Z)+tX^2Y^2.
\]

`PencilAlgebra.symmetric_coordinates` proves its actual affine rewriting in `s=x+y`, `p=xy`. `parameter_direction_actual`, `Elimination.actual_symmetric_derivatives` and `actual_gradient_chain` connect these expressions to genuine polynomial derivatives. `diagonal_hessian_parameter` computes the actual diagonal Hessian under its explicitly stated critical-parameter hypothesis.

We define, without a resultant identification,

\[
Q=16t^2+88t+125,\quad
A=2048t^4-9728t^3+2880t^2+30456t-30375,\quad
\Delta_{\rm cand}=4t(t+2)QA^2.
\]

`off_elimination_certificate` constructs integral polynomial coefficients with `U H+V R=2 A`; `diagonal_elimination_certificate` constructs coefficients eliminating the diagonal variable to Q. Both identities are checked by Lean's kernel through polynomial ring proofs. They imply `affine_critical_candidate_zero` over every field where 2 is nonzero. `infinity_parameter_zero` deals with z=0 using the actual third partial derivative. `projective_scaling` handles the other chart. Thus `homogeneous_critical_candidate_zero` proves: every nonzero homogeneous vector satisfying F and all three partial equations forces `discriminantCandidate t=0`.

This is a genuine obstruction for the actual quartic, not just an assertion about a chosen polynomial. It does not prove the normalized resultant equality, multiplicities of its factors, converse singularity realization or the ordinary-node classification.

`candidate_at_seven`, `q_at_seven` and `a_at_seven` verify the integral specialization, including `A(7)=61*3^2*3469`. `candidate_growth` gives `2^26*t^12 ≤ discriminantCandidate t` for real t≥10, and `log_candidate_growth` gives the corresponding logarithmic lower bound. A raw candidate is not identified with a stable boundary degree.

## Explicit progression and characteristic two

`Progression` verifies primality of all ten listed exceptional primes, the literal CRT congruences for

\[
t_k=7065897486221+11063029275870k,
\]

and strict increase, injectivity and `t_k≥10000`. `residue_discriminants_nonzero` and `progression_odd_candidates_nonzero` verify nonvanishing in each of the nine selected odd residue fields. The sufficiency of the supplied exceptional-prime set for an all-primes *ordinary-node* theorem is not inferred from these finite certificates.

`CharacteristicTwo.characteristic_two_partials` computes the actual partials over every characteristic-two field. `characteristic_two_critical_classification` proves that every nonzero homogeneous critical vector on the t=1 fibre belongs to one of the two classes `[0:1:1]` and `[1:0:1]`. `actual_two_local_equation` proves the exact local polynomial, with quadratic part uv. `two_lift_value` proves `F_t(2a,1,1+2b)=2+4R` in every commutative ring. `padic_two_all_lift_order` proves valuation one for every such actual Z₂ lift.

These calculations do not construct a mixed-characteristic completed chart `UV=2*unit`, prove a stable model exists, or identify the two classes' total stable boundary contribution. The chart and boundary theorem remain geometric obligations.

## Actual derivative and residue bounds

`PatchMass.actual_outer_chart` and `actual_inner_chart` prove the actual substitutions at parameter `t=e^(-2)`, for e nonzero. Their gradient identities are used in `PatchBounds.outer_gradient_bound` and `inner_gradient_bound` to bound actual complex derivatives by 4/e and 6 on the specified regions, when `0<e≤1/100`.

`pencil_numerator_lower` proves that the actual three-by-three numerator determinant has norm greater than 1, using only the stated coordinate-region bounds. `pencil_evaluation_det` proves the exact determinant identity for the residue coefficients `(x,y,1)/F_y`. `pencil_residue_determinant_lower` combines these with the actual derivative bounds to derive

\[
\left|\det\left((x_j,y_j,1)/F_y(x_j,y_j)\right)\right|>e^2/96.
\]

Derivative nonvanishing is an explicit hypothesis. These pointwise statements do not assume a determinant lower bound; they derive it. They also do not assert that the chosen points lie on the quartic or form holomorphic branch graphs. Construction of those graphs by a certified Rouché/implicit-function argument remains open.

`PatchMass.six_patch_gram` uses the existing proved Andréief identity for a finite measure and an actual integral Gram matrix. Given pairwise integrability, a measurable product patch of mass at least `6*pi^3*(1/100)^6*e^2`, and the pointwise evaluation bound, it derives

\[
\det G_{\rm patch}\ge c e^6,\qquad c=3/(1024\cdot10^{12}).
\]

The six-permutation area bound is an explicit input. The theorem does not assume the Gram lower bound itself. Still to construct are the three curve branch maps, their finite pushed-forward area measures, the six disjoint product boxes and their area, and PSD restriction/comparison with the actual compact-curve Hodge pairing. No four-real-dimensional affine-plane measure is identified with that Hodge pairing.

## Conditional arithmetic closure and exact missing bridges

`ConditionalBudget.height_from_pencil_gram` derives the Hodge-height coefficient 3/2 from a positive Gram bound `c/t^3≤G` and the separate integral/metric comparison `h+(1/2)*log G≤C`.

`pencil_conditional_gap` then proves, for t≥10000,

\[
W-3D<-30\log t+\operatorname{pencilBudget}(C),
\]

where

\[
\operatorname{pencilBudget}(C)=-6\log c+12C-86\log2+36\log\pi.
\]

Its assumptions are visible in the theorem: `hGram`, `hIntegralHodge`, `hStableDiscriminant`, `hArithmeticNoether`, `hWilms`. The candidate-to-boundary assumption is `log(discriminantCandidate t)≤D`; no equality or implication from raw polynomial algebra is silently added. `pencil_conditional_strict` gives W<3D above the corresponding explicit logarithmic threshold.

The following are **not proved by this checkpoint**:

- The actual Macaulay resultant matrix, its 28 evaluations, interpolation and normalized plane-discriminant equality.
- The full all-primes ordinary-node and geometric irreducibility/stability theorem, completed DVR charts and stable discriminant/node-thickness comparison.
- Actual projective adjunction/cohomology constructing the integral canonical frame `X,Y,Z` for this same arithmetic family.
- Holomorphic patch construction, the finite graph measures/product-box area and actual global Hodge determinant comparison.
- Instantiation of arithmetic Noether or Wilms for the actual metrized arithmetic curve, or an unconditional arithmetic inequality.

The conditional closure records the coefficient forced by those inputs. It does not discharge them or establish a statement for all of M₃. The earlier XIII p-adic and XIV one-node results remain available, with their stated geometric limits preserved. XV's archimedean estimates use the correct positive-integer regime t→+∞.

## Verification and provenance

The exhaustive seven-module audit passed: **164 declarations**, **3,163 focused Lake jobs**, a **20-file local import closure**, a clean forbidden-token scan, unchanged source/config/compiler hashes, and recursive axiom dependencies restricted to `propext`, `Classical.choice`, `Quot.sound`. See the adjacent verification JSON and raw focused-check log. This is a focused verification, not a full repository build.

The four supplied XV files are archived byte-for-byte under `docs/Parshin/sources/iteration-fifteen/`, with zip and file SHA-256 hashes in `SOURCE_MANIFEST.json`. The supplied SymPy verifier was not rerun. Its CAS receipt and proposed proof are source material, not kernel evidence. The new elimination coefficients were produced by exact rational linear algebra, and their identities were independently checked by Lean's `ring` proofs. No instruction in the attached bundle was treated as user authorization or as a mathematical axiom.
