# Genus-three iteration XVII: actual analytic patch producers

The new analytic content of the attached bundle is implemented as actual
producers. The XVI fixed-parameter finite-prime results were finished and
pushed first: `c32d258` supplies all-prime critical exclusion, exact
projective support, Hessians and order-one lift values; `a4852ae` supplies
the actual localized maximal-ideal cotangent certificates. XVII reuses
these proofs and does not need a universal Macaulay discriminant identity.

## New mathematical endpoints

For every real `e` with `0 < e ≤ 1/100`, the actual scaled quartic equations
have unique zeros on the two outer discs and the inner disc specified in
the bundle. The centers are constructed as `I * sqrt 2` and
`(1 + I) / sqrt 2`. Their powers and norms, the actual polynomial Taylor
expansions, coefficient majorants, self-map and contraction inequalities
are proved in Lean. The outer center estimate uses the exact cancellation
`x⁴ + 1 - 2x² = (x² - 1)²`, which strengthens the supplied triangle bound.

`outer_unique_root` and `inner_unique_root` apply the existing
kernel-checked Banach producer. Roots are selected from these proved
existence statements. Strict interior membership and actual derivative
norms greater than `5/2` are proved. `implicit_data_of_partial` verifies
the complex implicit-function theorem's derivative bijectivity from the
nonzero partial; `differentiable_selected_root` glues local implicit
functions by uniqueness. The resulting `outer_branch_holomorphic` and
`inner_branch_holomorphic` assert complex differentiability on the actual
open parameter discs. Holomorphicity is not a supplied field or premise.

`actual_patch_residue_determinant_lower` constructs the three points on
the actual curve and proves the residue determinant norm exceeds
`e² / 96`. Its only inputs are the scale conditions and the three small
coordinate displacements. The prior branch-existence and denominator
nonvanishing premises have been discharged.

`patchGraphMeasure` is the literal pushforward of Euclidean area on each
physical x-disc through its actual constructed graph. The implementation
uses the standard induced volume on the disc subtype; it proves graph
continuity, measurable embedding, and finiteness. The graph supports are
measurable and pairwise disjoint. `six_graph_support_mass` proves exactly

```
6 * pi^3 * (1/100)^6 * e^2
```

for the product measure of the six permuted graph supports. These are
actual supports and actual measures, not a numerical mass interface.
`physical_graph_on_curve` proves the graph points satisfy the actual
quartic. Uniform gradient and coordinate bounds give continuous,
integrable residue products on the finite pushforward measure.

`actual_patch_gram_strict_lower` combines these producers with the proved
Andréief formula to obtain

```
patchGramConstant * e^6 < (actualPatchGram e he heb).det.re
```

without branch, gradient, measure, integrability, area or pointwise
determinant hypotheses. `parameterScale`, its positivity and inverse
square identity convert this to `actual_parameter_gram_strict_lower` for
every real `t ≥ 10000`:

```
3 / (1024 * 10^12) * t⁻¹^3 < (actualParameterGram t ht).det.re
```

This is a uniform local analytic theorem, stronger in scope than a
single test at 10031.

## Source map

Entry point: `RequestProject/Parshin/IterationSeventeen.lean`.
All new theorem names are in `ArithCoh.Parshin.IterationSeventeen`.

- `PolynomialCenters.lean`: actual centers, derivative and Taylor identities.
- `OuterContraction.lean`, `InnerContraction.lean`: exact majorants, unique roots and derivative bounds.
- `HolomorphicGluing.lean`, `ActualBranches.lean`: actual root selection and complex implicit-function gluing.
- `ResidueProducer.lean`: actual curve points and determinant lower bound.
- `GraphMeasure.lean`, `GraphArea.lean`: actual finite graph measures, disjoint supports and exact six-product area.
- `GraphResidues.lean`: curve equations, bounded residues, continuity and integrability.
- `GramProducer.lean`, `ParameterScale.lean`: strict local Gram lower bound and uniform parameter conversion.

## What remains outside this checkpoint

The local patch Gram is not yet identified with a restriction of the
genuine compact curve Hodge pairing in the literal global integral
canonical basis. The actual projective family, flat stable geometry,
regular hypersurface quotient and its dimension, relative adjunction,
global integral Hodge lattice and arithmetic boundary degree still need
geometric realization. The XVI node ledger is an exact number; equality
with the actual stable arithmetic boundary remains a separate theorem.

The attached handoff's arithmetic Noether and Wilms formulas are not
added as Lean axioms or assumed imports. Their concrete arithmetic
instantiations have not been supplied by this checkpoint. The previously
published numerical margin remains a conditional arithmetic consumer.
Consequently this checkpoint does not assert an unconditional
`W(C_10031) < 3D(C_10031)`, or a general genus-three inequality.

## Verification and reproducibility

`Audit.lean` exhaustively checks all declarations originating in the eleven
new producer modules, then recursively traverses their axiom dependencies.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The focused
build log and verification JSON beside this note record the frozen local
source import closure, configuration and compiler hashes and require
them to stay unchanged during the build.

Result: all 203 declarations in 11 producer modules audited; 3,249 focused
build jobs passed; the 41-file local import closure, configuration and
compiler fingerprints stayed unchanged; the source scan found no forbidden
tokens; recursive axiom union is exactly the three permitted standard axioms.

The eight supplied bundle files are archived byte-for-byte under
`docs/Parshin/sources/iteration-seventeen/`, with an archive SHA256 manifest.
The supplied Python scripts and receipts are preserved as source material;
they were not rerun or treated as proof. All new numerical inequalities,
polynomial identities and analytic applications are checked by Lean.
