# Double-conic pencil: checked local producers and conditional global closure

Input: `g3_double_conic_global_closure_2026-10-07.md`, preserved as
`PRYM_DOUBLE_CONIC.input.md`, SHA256
`e3d961a8e11cfc8c1fe29bae43f7236c3d7285ca11b49329f99d26ea748c9097`.

All seventeen proof modules and package integration passed qualified Lake.
Fresh audits passed all 445 named public declarations and all
2358 loaded kernel declarations in the seventeen proof modules, including
private certificates and generated constants. The full repository build passed
9216 jobs; the source gate passed all 1,190 Lean files.

The family is the weighted complete intersection

    XZ - Y² = s w,
    w² = X⁴ + Y⁴ + Z⁴ + X³Y + 2XYZ² + 3YZ³ + Y³Z.

The local producer uses the actual quotient of weighted homogeneous
polynomials by the displayed ideal. Its degree-one and degree-two pieces
have proved free presentations, inject into the quotient ring, and ordinary
quadratic multiplication gives the Petri matrix with determinant s. The
finite/infinity ring isomorphism sends w to r(XZ-Y²) on sr=1. Restricting it
to the graded pieces and applying the computed residue factor yields the
Hodge and quadratic frame matrices, rather than supplying the desired
matrices or determinants as hypotheses.
These maps act on proved coordinate-ring pieces; they become geometric
Hodge/bicanonical frames under the direct-image and adjunction
identifications listed below.

The polynomial certificates use explicit identities checked by ordinary
Lean ring normalization. Externally generated rational witnesses are checked
by the kernel; direct finite-field certificates avoid silently specializing
rational denominators. The paper mentions a neighboring verifier and JSON
which were absent from Downloads. The certificate data were independently
regenerated. CAS check counts are provenance, not Lean proof counts.

## Results

Seventeen proof modules cover the following steps.

- `FiniteChart`, `ChartPieces`, `Overlap`, `Frames`, and `FrameRingLink`:
  actual weighted/ordinary quotient pieces, multiplication, ring overlap,
  residue Jacobian and frame transitions. The determinants are -r³ and r¹³;
  the Petri determinant-line transition is r and its infinity section is one.
- `PolynomialCertificates`, `ModularCertificates`, and `Compatibility`:
  characteristic-zero pointwise critical-shape equivalence, nonvanishing,
  13 critical points with distinct nonzero critical values, 26 simple roots
  of p(s²), and nonzero critical Hessians. Compatibility checks the actual
  first and second polynomial partials. Direct F101 certificates check
  separability/smoothness and p(0)=94. These three modules have 156 public
  declarations, including 93 theorems.
- `PolynomialGrowth` and `SmoothTail`: the actual degree-13 polynomial p,
  degree-26 P=p(s²), explicit coefficient coercivity and logarithmic errors,
  and absence of singular points on the compact real infinity tail
  0≤r≤1/12 in the affine and infinity charts; the final smooth-tail
  theorem quantifies complex points over these real parameters.
- `AllPlace` and `CompactMetric`: normalized local masses from one fixed
  Cartier comparison system, uniform bounds from its fixed vertical
  coefficients, and archimedean bounds from compact continuity/positivity
  for the same section.
- `Closing` and `GlobalClosure`: numerical Noether and the independent
  Horikawa identity yield the fixed-family slope bounds; the direct
  Noether consumer also proves the limiting ratio.
- `GoodPrime`: for m≥1, P(101^m) has order zero at101; the computed Petri determinant
  has order m, gcd(n,P(n)) divides P(0), and the global boundary mass grows
  away from101 under the geometric local-order identification.
- `ProducerConsumer` and `ActualClosure`: the published S6 coefficient-sheaf
  determinant lattices, the common Hodge section and individual arithmetic
  RR identities yield the normalized corrected packet estimates. The final
  consumer derives the W and D bounds internally.

For the normalized stable arithmetic invariants, the consumers prove

    D(n) = 26 log n + O(1),
    h_Hodge(n) = 3 log n + O(1),
    W(n) = 10 log n + O(1),
    |W(n) - (5/13)D(n)| ≤ C,
    W(n)/D(n) → 5/13.

The constants are uniform across specialization and varying finite
stable-reduction extensions because the model is fixed first and all masses
are divided by the extension degree. No final D, Hodge-height, W, slope, or
corrected-degree bound is an input field.

The actual corrected fractional determinant has raw arithmetic degree.
Writing d for the arithmetic field degree, the checked RR consumer gives

    degree(C)/d = 441W - 315D = -3780 log n + O(1),
    degree(C)/(756d) = (7W-5D)/12 = -5 log n + O(1).

The d normalization is retained even if splitting extensions vary. No Picard
identity sets metric errors, genus constants, or spectral corrections to zero.

## Explicit standard realization inputs

The weighted Proj stable family, flatness, residue adjunction and the
identification of the proved graded pieces with geometric direct images
remain standard geometric inputs. The Jacobian and Riemann–Hurwitz
interpretations give smooth genus-three fibers and nonseparating ordinary
nodes from the checked certificates. The stable-boundary/Petri Cartier-pair
identifications and one fixed proper normal integral comparison model supply
trait-order equalities and vertical coefficients. They do not supply the
final uniform bounds.

The actual S6 curve must be identified with the pencil specialization. The
consumer accepts 63 locally rank-one coefficient sheaves; their identification
as the distinct complete family of nontrivial 2-torsion root sheaves remains
a geometric input. Comparing λ(ω) with the Hodge H⁰ determinant
requires the actual H¹(ω) trace trivialization from connected fibers and
relative duality. Comparing λ(ω²) with its H⁰ determinant requires
H¹(ω²)=0. A displayed H⁰ basis alone supplies neither comparison. Actual
Prym H⁰ determinant identification also requires handling H¹(ωη): its
vanishing on smooth fibers with nontrivial degree-zero η, and any integral
or boundary cohomology/torsion corrections. LocallyRankOne alone does not
establish those root-specific properties. Actual
metric continuity/positivity, the common-section finite/infinite
identifications, numerical arithmetic Noether/Horikawa, and the individual
arithmetic RR identities also remain explicit inputs. The Lean consumer
uses actual determinant lattices once these inputs are supplied.
An isometry between the finite cochain determinant and analytic determinant,
and the geometric Quillen-metric realization, are not constructed here.

## Limits of this iteration

There is no Lean receipt here for the quotient multiplication's
characteristic-polynomial identity, exact critical quotient-ideal shape
identity, or either ternary discriminant factorization. The critical-value
census instead follows from an annihilation identity, an explicit recovery
polynomial, and proved bijections. Geometric interpretation remains separate
from these algebraic receipts.

The conditional fixed-family closure does not prove a universal moduli-space
BMY inequality or the missing global kernel-degree lower bound. Full nodal
boundary multiplicities are retained; a plane s²⁸ discriminant factor does
not mean twenty-eight stable nodes. No radical, conductor, abc, automorphism,
or splitting-degree claim is made.

## Validation and publication

`PRYM_DOUBLE_CONIC.validation.json` binds the proof sources, input,
focused logs, fresh named and aggregate kernel receipts, source gate, frozen
prior snapshot check, and full repository build. Prior published sources and
all 540 accepted S6 sources are unchanged. This iteration is published on
`codex/parshin-ramification`; merge work is deferred as requested.

The raw logs retain optional LibrarySuggestions exporter heartbeat PANICs in
the two actual determinant consumers. Both focused builds exited successfully;
their proof declarations passed the fresh kernel/axiom audit. The exporter
diagnostic is not a failed Lean proof check. Other unused-argument/tactic
warnings are also retained without rewriting the logs.
