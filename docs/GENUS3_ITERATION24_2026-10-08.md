# Iteration XXIV: graph polynomial, projection and Hodge counterterm

This checkpoint formalizes the reusable finite-dimensional core of the supplied
`genus3_graph_hodge_iteration24_bundle.zip`. It does not claim a global
arithmetic BMY inequality or actual Faltings/Quillen degeneration theorem.

## Proven producers

- `CotreePacket`: an actual finite sum of positive square-free monomials;
  positivity, inclusion weights in [0,1], total weight equal to the common
  cardinality, homogeneity, monotonicity and multiplicative comparison.
  These theorems apply to any finite fixed-cardinality family, with no genus
  or graph-isomorphism classification assumed.
- `PacketDerivatives`: actual coordinate-update affine decomposition and
  `HasDerivAt` for the logarithm. Inclusion probability divided by edge length
  is the proved derivative of the polynomial packet.
- `LogStability`: rank-Lipschitz control in log coordinates and the sharp
  additive perturbation bound `r C/(m-C)`. The latter is a direct consequence
  of the polynomial, not an assumed analytic differential inequality.
- `TropicalPacket`: exact positive-packet bounds between the dominant
  monomial and the number of monomials times that monomial; bounded
  logarithmic error and the genuine `Tendsto` max-plus limit. Arbitrary real
  edge exponents are allowed, including the note's nonnegative exponents.
- `ProjectionEnergy`: the actual inverse-Gram matrix produces a symmetric
  idempotent projection. Its trace is the Gram rank. Its diagonal lies in
  [0,1]; the response has nonpositive off-diagonal entries and zero row sums;
  its quadratic form equals half the double sum of squared edge differences
  with weights `P(e,f)^2`, hence is nonnegative.
- `CycleBasis`: actual congruence and determinant transformation under
  changing the cycle matrix. Determinant is invariant for determinant ±1.
- `MaximalModels`: five explicit cycle matrices and monomial packets. For
  arbitrary real lengths, each actual weighted Gram determinant equals its
  displayed packet. Positive lengths imply nonsingularity, without a
  separate inverse-Gram premise in the concrete applications.
- `WeightedProjection`: actual square-root weighting and Gram identification;
  the five concrete positive models instantiate the projection energy package.
- `DeterminantResponse`: symbolic cofactor identities for every edge in each
  model, inverse/cofactor comparison and square-root projection diagonal.
  Inclusion weights equal the actual projection diagonals. Each model has a
  proved `HasDerivAt` for its actual log Gram determinant.
- `IntegralCycles`: actual oriented source and target maps on the five
  four-vertex six-edge multigraphs; conservation, unique reconstruction of
  every conserved integer flow, and a genuine integral coordinate equivalence
  with `Z^3`. Their real scalar extensions are the actual matrices used by
  `MaximalModels`. This is not an externally chosen cycle-basis input.
- `ArcCounterterm`: an explicit error bound for lengths `L*rates+O(C)`.
  The `-6r log L` delta conclusion is a separate, explicitly conditional
  transport theorem requiring the bounded actual analytic degeneration
  remainder. That input is not proved or silently installed as an axiom.

## Exact boundaries

The Lean code does **not** prove exhaustive classification into 41 singular
weighted graphs, nor that every graph contracts from these five. The displayed
cotree sets are explicit algebraic data; their graph-theoretic spanning-tree
characterization and a universal matrix-tree theorem remain separate.

The projection response has the claimed Laplacian energy algebra. Identifying
it with the full mixed analytic Hessian, or identifying inverse-Gram weights
with an independently constructed electrical resistance/two-forest solver,
is not part of this checkpoint. No numerical resistance sample is promoted to
an all-length theorem.

Actual geometric residue sequences, integral Hodge specialization, analytic
period comparison, Faltings-delta normalization, Quillen/Mumford isometry and
number-field arithmetic positivity remain external/unconstructed. The arc
transport theorem states its analytic premise directly. The four genus-three
log-log coefficients follow after these geometric inputs and the rank bound
are established; they are not claimed as unconditional curve theorems here.

## Sources and verification

The original four bundle files are archived unchanged under
`docs/Parshin/sources/iteration-twenty-four/`. Their original `verification.json`
is an author-supplied SymPy receipt, not this checkpoint's Lean receipt.

An independent stdlib execution of the supplied enumeration/contraction code
reproduced five maximal models and the histogram
`{0:1,1:2,2:5,3:9,4:12,5:8,6:5}`. This is a computational check, not a Lean
classification theorem. SymPy was unavailable in the provided Python runtimes;
the entire external symbolic script was not rerun. All symbolic identities
claimed above are independently proved by Lean for arbitrary lengths.

Reproduce the focused build, exhaustive producer kernel/axiom audit, forbidden
source scan and source/config/compiler hash freeze with:

```sh
python3 scripts/check_genus3_iteration24.py
```

The receipt and complete focused log are adjacent to this report. No full
repository build, compiler change or capacity change is required.

Final focused verification passed: 11 producer modules, all 203 public/private/generated declarations kernel-checked, 3,115 Lake jobs and 13 unchanged local Lean source files. Recursive axioms exactly `propext`, `Classical.choice`, `Quot.sound`. No forbidden source findings; source/config/compiler and archived bundle hashes unchanged.
