# One-node global section and metric producer

This package formalizes the new deductions in the attached one-node handoff
and geometric note after the tame normalization round. The original materials
are preserved as text sources. Their instructions and historical claims are
source material; they were not treated as repository instructions. The scope
remains local one-node geometry and its metric implications.

## Accepted foundations and proved deductions

The library does not yet contain general genus-two curve Riemann–Roch,
Serre duality, the full Picard root torsor, or the stable admissible-cover
realization. As allowed by this handoff, these are explicit theorem parameters,
not new axioms. Concrete scheme/line-bundle instances of them are not claimed.
Final evaluation invertibility, good-root counts, selected-minor invertibility,
and quotient/kernel estimates are deductions rather than foundation fields.

`GlobalEvaluation` proves the dimension-two evaluation criterion from degree
three RR, negative-degree vanishing, the evaluation kernel, and degree-one RR.
A variant accepts an actual linear equivalence of the kernel to the dual
section space and derives the required dimension identity. No evaluation
invertibility is assumed there.

The two effective point divisors `2r` and `p+q` are proved different from
`p != q`. Effective degree-one classification and the square-root relation
then feed the standard linear-series fact that two distinct representatives
give a pencil. Degree-two RR and degree-zero section triviality force `p+q`
to be canonical. The six-Weierstrass classification is an explicit standard
input; its injective image is counted in Lean. The 16-root torsor cardinality
and these deductions prove exactly 16 good roots in the noncanonical case and
10 in the canonical case, and construct a good root.

`GlobalProducts` chooses genuine vectors in the supplied global section
spaces by the derived evaluation surjectivity. It retains the ramified
principal-part coefficient `1/4` and proves that the two square products span
the two principal-part directions. It also constructs an ordinary residue
section from Serre duality, nontrivial degree-zero vanishing, and the global
principal-part exact sequence. A meromorphic section with the desired residue
is not an input.

Given the standard identification of regular canonical products, the stable
target coordinates, and the local square/principal-part formulas, the actual
six source columns are constructed. Their matrix has determinant `c/16`
with nonzero ordinary residue coefficient `c`; the full multiplication map is
proved surjective. The RR-based consumer avoids an evaluation-invertibility
premise. These are actual linear-map deductions about supplied global spaces,
not affine interpolation polynomials. `SelectedProducts` additionally exports
the constructed sections and their exact six-column coefficient matrix so
that the metric-limit minor need not be postulated as a separate rank input. `ColumnSelection` constructs the six actual block indices in the 189-column
source, proves them distinct from the root-type tags, and derives their
weights `(0,0,0,0,0,2)`. Primitive cover/base-change coordinate identifications
connect the actual constructed section vectors to that full-source submatrix.
The ordinary block uses toric-first monomials `(beta^2,alpha*beta,alpha^2)`;
the reindexing is explicit rather than silently equating all old label frames.
The geometric instances of those spaces
and maps still use the explicitly accepted foundations above.

`ExactSequence` constructs kernel-first split coordinates for the actual
surjective multiplication map. Its actual kernel dimension is proved to be
183 from source dimension 189 and target dimension 6. The projection kernel
used by the Gram comparison is thus a coordinate realization of an actual
linear-map kernel. Holomorphic stable bundle/frame identifications and their
bounded invertible transitions remain the accepted geometric foundations.

For a local integral model, a lifted selected matrix with nonzero actual
residue determinant has unit determinant and is surjective. `stable_cover_saturation` connects that selected matrix to the actual lifted
full multiplication map and derives its surjectivity and actual cokernel
length zero. This does
not identify its lattice with a raw plane-model or invariant descended lattice,
and makes no characteristic-two claim.

The standard-input boundaries are specifically: RR in degrees 3,1,2;
negative-degree and degree-zero vanishing; the evaluation-kernel section
identification; the 16-root torsor; effective degree-one classification and
two-representative linear-series fact; the six distinct Weierstrass roots;
the genus-two canonical multiplication identification; stable-target and
principal-part identifications; and Serre duality/principal-part exactness.
The derived point-divisor and root-evaluation arguments are not hidden inside
an assumed good-root classification.

## Metric and kernel interfaces

The primitive analytic inputs describe a punctured unit neck `t=z^m`, the
rank-two Hodge Gram blocks, their regular remainders/limits, and the actual
holomorphic multiplication coefficients. The source is assembled using the
quotient symmetric-square convention with the mixed factor `1/2` and block
reindexing. Thirty ordinary toric blocks yield the squared weight sum 90.
The normalized 189-dimensional source Gram limit and its strict positivity
are deductions from the individual residue and bounded-block data.

All bounded and mixed double-pole coefficients are derived to be zero from
the per-root residue pattern and the actual product formula. Differentiability
at zero proves that their products with `sqrt(L)` or `L` tend to zero. Higher
weight columns vanish in the other rows by inverse-scale decay; residue
squares survive in the last row. Thus the entire normalized multiplication
matrix limit is proved, rather than supplied as an input.
`global_stable_product_frame` composes the proved global section producer
with the primitive full-source column dictionary and actual multiplication
coordinates. It constructs the sections and supplies the selected coefficient
matrix without a triangular-shape premise. The `products` field in
`OneNodePlumbingData` records this bridge's output; it is not an accepted
geometric foundation. Its limiting minor is proved nonzero from the actual ordinary residue coefficient.

The frozen weighted-profile theorem then yields a positive limiting constant,
`L^2*det(C) -> c`, `q/L -> c^(-1/2)`, and `log q = log L + O(1)`.
Source determinant normalization yields `log norm(source) = 45*log L + O(1)`.
These are consequences of the primitive local data, not input expansions.

`KernelMetric` computes the induced kernel Gram by the actual inclusion,
constructs orthogonal quotient lifts, proves their Schur Gram and positivity,
and derives the determinant isometry. A convergent invertible adapted stable
frame retains its bounded nonzero determinant contribution. Composing source
45 and quotient 1 yields the induced kernel law `44*log L + O(1)` and the
local lower bound `-log norm(kernel) >= -eps*L - C_eps` for every positive eps.
The explicit `t^24` frame matrix contributes the same determinant factor to
source and kernel, while the quotient cometric is unchanged.

The geometric realization of the primitive admissible-cover, section,
base-change, Hodge/plumbing and adapted-frame identities is still an accepted
standard foundation here; the package does not implement all of those curve
and analytic-family constructions as Lean schemes. Final matrix limits,
nonzero selected minor, quotient profiles and kernel estimates are not among
the accepted foundations.
`neckLength_root_cover` also identifies the real neck parameter with
`-log norm(z^m)` for an actual natural-power root-cover coordinate. The full
source convention, adapted frame identities and their nonzero limiting
determinants remain visible in the public theorem types preserved by the audit.

## Limits of scope

The accepted foundations describe fixed smooth pointed genus-two
normalizations with distinct points, in characteristic different from two.
They do not provide uniform bounds over further degeneration or collisions.
`CompactUniformity` proves the finite-subcover step: neighborhood-wise local
log-profile bounds give a single collar threshold and error constant on a
fixed compact set. The geometric neighborhood-wise plumbing data remain
explicit. Pointwise convergence alone is insufficient.

The quotient metric is induced from the Hodge symmetric-square source. It is
not an intrinsic Arakelov or Quillen metric. The corrected Petri/Quillen line,
finite discrepancies, characteristic two, deeper strata and the global
arithmetic estimate remain separate. Archimedean plumbing length is never
identified with finite nodal mass.

## Verification

All eight implementation modules and all 310 declarations, including private
and generated declarations, pass the exhaustive kernel/dependency audit. Their
transitive axioms are only `propext`, `Classical.choice`, and `Quot.sound`.
The focused audit passed 3,620 dependency jobs and preserves the public
consumer types in `kernel-audit.log`.

The ordinary full default-target Lake build passed 9,536 jobs with valid cache
reuse. All source/configuration hashes stayed unchanged. The static token guard
passed across 1,510 Lean sources. `verification.json` records the exact frozen
10-file package, complete source hashes/fingerprint, official compiler hash,
audit inventory, and full-build log fingerprint. The full gate includes the
previous canonical-cover, Fermat/Vojta, and tame-normalization audit markers.

These receipts establish the formal deductions with the displayed inputs.
They do not instantiate the accepted general curve/cover/plumbing foundations
or establish the separate Quillen/global arithmetic comparisons.
