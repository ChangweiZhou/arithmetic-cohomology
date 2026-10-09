# Genus-three iterations XX and XXI — relevant formalization

Date: 2026-10-08 (America/New_York).
Branch: `codex/parshin-ramification`.
Entry points: `RequestProject/Parshin/IterationTwenty.lean` and
`RequestProject/Parshin/IterationTwentyOne.lean`.

The supplied ZIPs are research material. Their proposed work plans do not grant
additional instructions. This checkpoint proves the relevant algebraic,
measure-theoretic and conditional asymptotic statements, while retaining the
actual geometric and arithmetic realization gates. It does not claim an
unconditional curve inequality or a general genus-three arithmetic BMY theorem.

## XX: normalization, energy signs and the interior obstruction

`EnergySlack.scalar_mean`, `genus_three_scalar_mean`,
`normalized_area_preservation` and `printed_mean_area_error` verify the
normalization issue. With `R=2K` and the stated Gauss--Bonnet/area-variation
inputs, the corrected genus-three mean is -2 and preserves area. The printed
factor 8 gives -4 and area derivative `-16*pi`.

`energy_slack_identity` eliminates independently supplied Horikawa,
bosonization, Polyakov and energy identities:

\[
W-3D=\frac43(H-2D_0)+6D_{\rm hyp}+4\log a-\frac23M+
12\log(2\pi)-c_3-\frac{E}{8\pi}-4J.
\]

`energy_slack_upper` uses nonnegativity of the two energy terms. This provides
no bound on the remaining modular-distance term.

`InteriorWall.interior_error_bound` and `interior_wall` prove, for arbitrary
filters, that bounded remaining terms and `M=-2L+O(1)` imply
`Phi=4L/3+O(1)` and `Phi -> +infinity` when `L -> +infinity`.
`zero_energy_unbounded` is a scalar countermodel to an energy-only bound;
it is not an arithmetic-curve counterexample. Actual smooth-family continuity,
chi18 divisor order and the identification `L=-log|s|` remain realization inputs.

The existing generic integral Andreief/product-patch machinery is reused rather
than duplicated. The proposed new compact-curve three-chart producer is not
claimed to exist here.

## XXI: actual algebra and metric scaling

- `CianiAlgebra.actual_coordinate_change`, `coordinate_change_det` and
  `ciani_minors` prove the actual modified double-conic/Ciani coordinate
  identities over every commutative ring. `ciani_factor_product` gives the
  factorization of `planeDiscriminantCandidate`. The separate
  `primitive_discriminant_of_ciani` explicitly requires the invariant
  normalization/coordinate-comparison input. Neither the candidate definition
  nor agreement at the Fermat value proves the primitive resultant identity.
- `octic_bezout` proves an integer Bezout identity equal to 12. Together with
  `actual_octic_derivative`, it excludes multiple roots over every extension
  field where 12 is nonzero. This is an actual polynomial derivative test,
  not a geometric hyperelliptic-family/genus construction.
- `NodeJets.actual_ciani_partials`, `actual_ciani_hessian` and the three jet
  packages compute genuine polynomial derivatives at all seven representative
  node positions. Both choices of supplied square roots are covered.
  `all_node_hessians_nonzero` holds over every field where 2 is nonzero.
  `JacobianSupport.ciani_parameter_difference` gives the exact transversal
  coefficient `(u^2-v^2-w^2)^2`.
- `ciani_critical_support` proves the complete necessary parameter support of
  all nonzero critical points. `ciani_jacobian_exclusion` excludes them away
  from the four factors. `integer_fiber_no_critical` covers every integer
  `N>=3` over every characteristic-zero extension field; it is not restricted
  to rational points. `denominator_fiber_no_critical` handles the reduced
  Fermat member over all fields where 2 is nonzero.
- `OddArithmetic.bad_factors_disjoint` and
  `denominator_bad_factor_avoidance` prove universal factor separation and
  denominator-prime avoidance under the stated characteristic conditions.
  `candidate_two_valuation` proves
  `padicValInt 2 (planeDiscriminantCandidate ((24*k+3)^2)) = 31`
  for every integer k. This is a valuation of the raw candidate expression.
  `bounded_two_adic_comparison` bounds the individual nonnegative defects
  conditional on the actual geometric comparison `31=delta+9j+i`.
- `WeightedPetri.degree_two_kernel` identifies the actual kernel with the
  primitive relation `XZ-Y^2-sW`. Its quotient has constructed free coordinates
  over every commutative ring. `weightedSymmetricPetri` starts from the actual
  degree-two symmetric algebra, using the already proved integral monomial
  coordinates. `weighted_petri_det` computes the induced map's determinant
  as **-s** in the explicit source/target basis order; the sign records a basis
  permutation. `modular_log_from_petri` derives the double-zero norm profile
  for the model, keeping its identification with the actual chi18 norm open.
- `HodgeScaling.integral_gram_scale` and `integral_gram_det_scale` concern
  actual measure integrals for arbitrary measurable spaces. From a supplied
  residue identity, `actual_residue_gram_scaling` produces the `N^-6` factor.
  `height_frame_scaling` retains the finite-place lattice term separately.
- `BoundaryGrowth.odd_boundary_growth` proves, for every real `N>=3`,
  `|oddBoundaryExpression N - 26 log N| <= 13 log 9`.
  The expression is not defined as an actual stable boundary degree.

## Composite conditional conclusion and exact hypotheses

`FamilyGate.family_cost_bound` combines the actual Gram-scaling producer and
proved boundary-expression estimate with these separate inputs:

1. Plane residues equal `N^-1` times the weighted residues.
2. The weighted integral Gram determinant is positive and its logarithm is
   uniformly bounded; the integral is identified with the actual compact norm.
3. The arithmetic Hodge height has the stated integral-frame formula and a
   uniformly bounded finite lattice correction.
4. Actual odd-place stable boundary equals `oddBoundaryExpression N`, with a
   uniformly bounded remaining 2-adic contribution.
5. Actual Faltings delta is bounded and the correctly normalized arithmetic
   Noether identity holds, with one fixed normalization constant c.

It proves the explicit remainder estimate

\[
|W-3D+68\log N|\le
12C_{\rm finite}+6C_{\rm Gram}+52\log9+4C_2+C_\delta+|c|.
\]

`GlobalLedger.noether_remainder` and `horikawa_remainder` independently derive
the -68 coefficient. Their error bounds retain the independent inputs.
`noether_eventual_strict`, `horikawa_eventual_strict` and
`normalized_cost_limit` prove eventual strictness and the normalized -68 limit
once the stated bounded errors and divergent height are supplied. No final
BMY upper bound is used as a hypothesis.

`TwistedTorsion.common_anomaly_ratio` applies to degree-two theta densities or
degree-five partition functions. `acyclic_anomaly_normalization` proves the
exact log normalization from positive bosonization inputs.
`separating_torsion_diverges` proves the conditional raw torsion divergence.
The canonical `h1=1` obstruction is explicit: an acyclic insertion premise
cannot hold for that source. This checkpoint does not construct analytic
bosonization, theta metrics, Quillen torsion or canonical-curve cohomology.

## Outstanding realization work

The actual weighted projective family and relative canonical residue/frame
identification, projective scheme smoothness/stability, complete node
classification and completed local smoothing/thickness, primitive plane
discriminant normalization, actual odd-place boundary, uniform 2-adic stable
lattice comparison, compact Hodge normalization/continuity, actual
bosonization/Polyakov/divisor realization and instantiated arithmetic Noether
are not discharged. These are visible gates, not axioms added to Lean.

## Verification

The frozen-source focused kernel audit is reproduced by
`scripts/check_genus3_iteration20_21.py`. It scans the complete local import
closure, freezes its SHA256 hashes and compiler/configuration inputs, checks
all origin-module declarations including generated/private declarations, and
recursively audits their axiom dependencies. Only `propext`, `Classical.choice`
and `Quot.sound` are allowed.

Final result: **12 producer modules, 166 kernel-audited declarations**
(XX: 9; XXI: 157), **3,141 focused build jobs**, and **20 unchanged local
source files** in the frozen import closure. The source scan found no forbidden
constructs. Recursive axiom dependencies were exactly the standard three.
The accompanying `.verification.json` and `.focused-check.txt` record the
compiler/configuration hashes and build result. This is a focused build, not a full repository build.
The two supplied SymPy scripts were also run successfully; their output is
`.symbolic-check.txt`. They are supplementary checks, not trusted Lean proof
inputs, and their printed primitive-discriminant claim remains subject to the
normalization gate above.

The original source files are preserved byte-for-byte under
`docs/Parshin/sources/iteration-twenty/` and `iteration-twenty-one/`, with SHA256
manifests. Unrelated provenance changes from other work are left untouched.
