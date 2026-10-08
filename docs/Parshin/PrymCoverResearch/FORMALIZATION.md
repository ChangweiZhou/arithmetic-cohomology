# Common-cover Prym proof coverage

The source is `prym_cover_reduction.tex`. The Lean entry point is
`RequestProject/Parshin/PrymCommonCover.lean`. The deductions use the standard
geometric and analytic inputs listed below. They do not construct the
maximal mod-two cover as an arithmetic stable family or prove the global
multiplication-kernel inequality.

| Paper argument | Lean implementation |
| --- | --- |
| Degree, root count, cover genus, dimension counts and genus-independent exponent six | `PacketClass` |
| Norm/Prym class from the single-root boundary formula and pushforward census; general-genus boundary coefficient | `PacketClass` |
| Full common-cover packet regrouping, retaining determinant of cohomology | `PacketClass`, `CharactersDeterminant` |
| Actual characters, Fourier projectors, characteristic-zero sector decomposition and graded multiplication; orthogonality from deck-invariant inner products | `Characters` |
| Walsh matrix, determinant and actual regular-representation lattice quotient cardinality | `Characters`, `CharactersLattice` |
| Normalized multiplication scalar and pulled-back L2 isometry for every positive degree, specializing to 1/8 | `Characters`, `MetricNormalization` |
| H0/H1 exterior-power, dual and tensor determinant-line transport | `CharactersDeterminant` |
| Weighted flow energy, actual simple-path currents, Thomson principle and probability energy versus resistance diameter | `GraphEnergy` |
| Harmonic incidence, Laplacian pullback, edge energy scaling, deck-invariant push-pull and division by actual cover degree | `GraphCover` |
| Continuous probability-energy chain and exact continuous cover-energy identity from actual atomic stages | `EnergyLimits` |
| General separating genus and masses, actual interval integrals and the two normalized probability-energy constants | `IntervalEnergy` |
| Bipartite and banana graphs, explicit unit Poisson solutions, all resistance types, theta/tau/epsilon computations | `BoundaryGraphs` |
| Continued sector zeta functions: derivative and zeta logdeterminant additivity | `Analytic` |
| Normalized period-Gram limit, determinant growth and intrinsic Hodge/delta/Quillen profiles | `Analytic` |
| Separating and nonseparating delta/Quillen defects, actual double base-change rescaling and inverse-sixth degree signs | `Analytic` |
| Symmetric-square Gram determinant and the separating source coefficient 135/2 | `Analytic` |

## What is proved from the inputs

The finite energy estimates use actual finite graphs, potentials, currents
and unit Poisson equations. Simple paths produce actual comparison currents;
weighted-square positivity and Thomson's principle prove the bounds. A final
energy inequality is not a field of the input data. Likewise harmonic
incidence and actual edge expansion imply the Laplacian and energy pullback
identities. The deck action's transitivity and invariant weights imply
push-pull, rather than assuming the final energy identity.

Continuous statements use convergence of the energies of actual atomic
graph stages. The diameter statement additionally uses convergence of the
actual stage resistance diameters; the exact cover identity additionally
uses convergence of the actual base energies. These are the continuous
resistance-kernel approximation inputs, not assumed energy bounds.

The one-node calculations construct actual finite graph Poisson solutions.
The separating graph is K16,4 with 64 edges of length ell. The
nonseparating graph has two vertices and 32 edges of length ell/2 relative
to the original smoothing parameter. Its cover volume is 16 ell, not
64 ell. The graph invariants are computed from these electrical data.
The standard identifications with geometric admissible measures and with
the tau/theta/epsilon invariants are separate foundations.

A positive limit of the normalized period Gram implies the b1 log L
term in its log determinant. Continuous de Jong remainders and the exact
Hodge/delta/Quillen comparison imply the analytic profiles. Their log L
terms cancel in the Quillen norm. The rescaling t=u^2 is handled before
extracting coefficients. The inverse-sixth norm coefficient and its
negative contribution to arithmetic degree are both proved. Helpers
consuming an already-established LogExpansion remain intermediate
consumers: their coefficient producers are the period-matrix limit, raw
intrinsic remainders and actual graded Gram/frame comparisons.

## Explicit realization obligations

The following are not constructed by these Lean modules:

- The actual connected maximal mod-two cover of a curve, its geometric
  genus and character-labelled H0/H1 spaces, equivariant Serre duality,
  canonical multiplication and compatible algebraic/analytic comparison.
  The exterior/dual tensor transport retains both cohomological degrees;
  factorization into the root determinant lines additionally uses the
  standard determinant-of-direct-sum isomorphism and geometric sector
  identifications.
- The geometric Picard group/norm line and the single-root Prym-Hodge
  boundary formula and root ramification census. `PacketClass` proves their
  tensor/class consequences; it does not assert that the class is positive.
- Covering integration for the raw L2 metric, deck invariance and the
  sector spectral decomposition/continued zeta functions. Spectral
  factorization concerns the pulled-back base metric. It supplies no
  identification with the cover's intrinsic Arakelov metric.
- Geometric realization of the two stable cover graphs, component genera
  and canonical measures, and the standard electrical epsilon formula.
  The interval formulas prove actual integrals and mass arithmetic, not
  weak Poisson identities or pushforward identities of actual Measure
  objects. The electrical banana graph orients every edge the same way.
  A concrete harmonic morphism to the base loop must instead orient half
  the edges each way; such a concrete cover instance and its orientation
  transport are not constructed here.
- General connected-graph unit Poisson existence and resistance-kernel
  atomic approximation. The two displayed finite boundary graphs have
  explicit Poisson producers and need no assumed numerical resistance.
- Actual period maps, normalized positive period-Gram limits, de Jong's
  continuous delta remainder, regular frame comparisons and the
  intrinsic Hodge/Quillen normalization constant.
- An integral equivariant cohomology model, its boundary extension, the
  dyadic lattice comparison and the anomaly between pulled-back and
  intrinsic metrics. The Walsh index 2^192 is only the index of the
  regular-representation character matrix; it is not the actual Prym
  cohomology-lattice index. No dyadic splitting or zero dyadic error is used.

The nonseparating boundary does not come with a proved comparison to the
regular frames of the 63-root packet. The separating source profile uses
actual Gram/frame comparison data. Neither calculation gives the global
kernel-degree lower bound, a global packet upper bound or arithmetic BMY.
Negative delta defects are proved for these two specified maximal-mod-two
one-node test cases. They are not asserted for arbitrary harmonic covers,
and their coefficients must not be added to infer multi-node defects.

## Verification

`Audit.lean` lists principal proof receipts. `KernelAudit.lean` additionally
checks every declaration belonging to the eleven implementation modules,
including private and generated declarations, and collects their transitive
axiom dependencies. The allowed axioms are `propext`, `Classical.choice` and
`Quot.sound`. These checks do not discharge the displayed geometric
hypotheses. The ordinary full Lake build, source
scan and listed axiom audit are distinct checks. `CHECKS.json` records their
results and the exact source hashes. The completed checks cover 112 listed
receipts and all 736 declarations of the eleven implementation modules.
The joint ordinary Lake build passed 9456 jobs, with the complete 1430-file
project source scan passing and all frozen source hashes unchanged.

The exact rational companion computations in `verify_cover_graph.py` and
`cover_graph_checks.json` remain supplemental checks, not Lean proofs.
The source paper gives the primary references: Farkas--Ludwig for the
Prym-Hodge boundary formula, Cinkir for electrical graph invariants and
de Jong for intrinsic degeneration/Quillen comparisons. The classical
packet class coefficients are not claimed as original results.
