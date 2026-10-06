# Literal archimedean chart construction: bounded checkpoint

2026-10-06 UTC. Branch `iteration-11-sparkie-internal-dolbeault-determinant`.
Predecessor: finite Hermitian checkpoint `87dbc2671c69aefe42f5720f81bb9d4c6c961ba5`,
which extends checked S6 `e1af08190c8834e0d0b8c28a7532f9c060ae628b`.

The bounded construction is kernel-checked: **13 modules** (ten implementation
modules and three audits), with **112 named axiom closures**, all limited to
`propext`, `Classical.choice` and `Quot.sound`. The exact local and conditional
geometric scope is stated below. Publication and private restoration are
recorded separately; no full-repository build is claimed.

## 1. Actual algebraic complex fibres, with an explicit smoothness boundary

`AlgebraicFibres` constructs the scheme-theoretic generic fibre of the existing
`ProjectiveFlatRelativeCurve K`, and its further base change along an actual
embedding `σ : K →+* ℂ`. `complexFibreDirectIso` is the genuine pullback-pasting
isomorphism with direct base change from `Spec 𝓞_K`; its projection squares are
proved. Properness of these algebraic morphisms follows from the original
closed projective embedding and base-change theorems.

The existing projective-flat and LCI structures are unchanged. Neither
structure implies smooth generic fibres. `complexFibreMap_smooth` explicitly
requires smoothness of the actual generic-fibre map.
`complexFibreMap_smoothOfRelativeDimensionOne` separately requires smooth
relative dimension one of that map. These are additional hypotheses of the
new analytic prerequisite statements, not conclusions extracted from LCI or
properness. Singular degeneration is outside this checkpoint.

`complexLine` is the actual pullback of the original algebraic module sheaf.
The existing local-rank-one condition is transported through genuine pullback
maps and isomorphisms. `ComplexRationalPoint` is the type of `Spec ℂ`-valued
points over `Spec ℂ`. No analytic topology, manifold, analytic coefficient
bundle, or metric is installed by these definitions. The Zariski topology is
not being substituted for the analytic topology, and algebraic properness is
not asserted to prove analytic compactness without an analytification bridge.

## 2. Polynomial equations now have their actual analytic derivative

`PolynomialDerivative` constructs

    polynomialFDeriv p z (v) = ∑ i, eval_z(pderiv_i p) * v_i

as a continuous linear map, and proves `HasFDerivAt` and `fderiv` equalities for
actual multivariate polynomial evaluation and finite tuples of polynomials.

`PolynomialJacobian` applies this to the actual relations of a submersive
presentation and the actual complex algebra point. The relations vanish at
that point. Its designated derivative minor is the derivative of the actual
equation map composed with the selected-coordinate inclusion, including a
`HasFDerivAt` theorem on the corresponding affine slice.

`presentationDerivativeMinor_matrix` proves that the resulting analytic
matrix is the **transpose** of the evaluated algebraic `jacobiMatrix`.
`presentationDerivativeMinor_det` then identifies its determinant with the
complex point's value on the presentation Jacobian. The actual
`jacobian_isUnit` proves bijectivity; `presentationDerivativeMinorEquiv` is
constructed from that derivative, not supplied independently.

`PolynomialImplicit` applies the existing implicit-function theorem to the
actual family

    (u,v) ↦ relations(z + u + selectedCoordinateInclusion(v)).

It proves smoothness and partial-derivative invertibility, and obtains a
solution smooth at zero, with the original base value, vanishing relations
near zero, and local uniqueness. The ambient parameter `u` may be redundant. This is an actual
local equation solver, **not** a dimension-one chart or a global analytic atlas.

## 3. Literal smooth test functions and the continuous Wirtinger operator

`TestFunctionDerivative` uses Mathlib's actual smooth compactly supported
functions `𝓓_K(ℂ,ℂ)` and `𝓓(Ω,ℂ)`, with their derivative-seminorm and locally
convex test-function topologies. It proves

    N_n(Df) ≤ N_(n+1)(f),

then constructs `fixedFDerivCLM` and `testFDerivCLM` from the actual real
Fréchet derivative. Continuity is proved, not inserted as a structure input.

`ChartWirtinger` proves that this topology is also a complex vector-space
topology and constructs the actual continuous complex-linear coefficient
operator

    chartDbar f(z) = (D f(z)(1) + i D f(z)(i))/2.

Its support is contained in the original support. The separate regressions
`localDbar_id` and `localDbar_conj` concern **unbundled pointwise functions**.
The identity and conjugation functions on all of ℂ are not claimed to be
compactly supported test functions.

The differential is the Wirtinger/Dolbeault derivative. No heat operator,
finite-dimensional replacement, spectral basis, or torsion scalar enters.

## 4. Actual forms, exterior derivative, orientation, and local Stokes

`ChartForms` defines `dz` and `dbarz` as actual continuous real-linear
one-forms on the tangent plane, and `wedgeOne` as an actual continuous
alternating two-form. Their coefficients in the positively oriented frame
`(1,i)` are proved:

    dbarz ∧ dz ↦ 2i,       dz ∧ dbarz ↦ −2i.

The `(0,1)` and `(1,0)` type laws and their complementary wedge coefficient
are proved. Two `(0,1)` forms wedge to zero on this complex one-dimensional
chart. `localDbar_squared` expresses the resulting pointwise `(0,2)`-form
vanishing. It does not assert that the scalar coefficient endomorphism
`chartDbar` composed with itself is zero.

`ArithCoh.Archimedean.extDeriv_form10_eq_localDbarComplementary` identifies
**the full two-form**, not just its integral, with Mathlib's ordinary real
exterior derivative of `t dz`, under `DifferentiableAt ℝ t z`. Thus the
coordinate formula and its `2i` orientation factor are tied to a genuine
exterior differential.

`ChartStokes` proves the required directional integrability from actual
compact support and derives integration by parts from Mathlib's real
Fréchet-derivative theorem. Consequently the integration pairing

    chartIntegrationPair a t = 2i ∫ a(z) t(z)

is the integral of the actual complementary wedge and satisfies

    pair(dbar f,t) + pair(f,dbar t) = 0.

This fixes the sign needed by the existing `ConeAlgebra.chain_adjoint`
consumer. No global Stokes theorem or compatibility with S6's arithmetic
residue trace is claimed here.

## 5. Actual continuous-dual currents and regular-current compatibility

`ChartCurrent Ω` is the complex continuous dual of `𝓓(Ω,ℂ)`, with the strong
topology of uniform convergence on bounded sets. `chartCurrentDbar` is its
**constructed continuous negative transpose**, and its evaluation identity
is proved. Evaluation is separately continuous.

`ChartRegularCurrent` constructs an actual integration current from a smooth
compactly supported coefficient. Continuity follows from the proved bound

    |∫ f t| ≤ ‖f‖_sup ∫ |t|.

`chartCurrentDbar_regular` proves that this integration map intertwines the
actual smooth derivative with the continuous-dual transpose, using the proved
Stokes identity. The integration pairing is separately continuous.

No joint continuity of the test/current evaluation or integration pairing is
asserted. Continuity of the whole assignment `t ↦ chartRegularCurrent t` into
the strong dual is also not asserted. An arbitrary `ChartCurrent Ω` need not
have compact support: compact support here belongs to the **test functions**
and the particular regular-current coefficients. This analytic support
convention is distinct from the arithmetic mapping cone's compact polarity.

## 6. Verification and runtime qualification

The ordinary inherited qualified guard remains unchanged: 4.5 GiB RSS,
8 GiB admission, 3.25 GiB live reserve and 180 seconds, with one compiler and
fresh source pins. The original 32-target algebraic named audit alone has a
new, prospectively approved, exact-source one-use 6 GiB RSS allowance. Its
admission threshold, live reserve, time bound, locks and owned-process
stop/drain rules are unchanged. This is not an inherited S6 exception.
Each accepted source has a terminal focused receipt, exact recursive local
input hashes, emitted artifact hashes, successful log, and a passing guard
with an empty owned process group. No full-repository build has run.

The first derivative attempt hit the retained time bound. Subsequent bounded
checks isolated and repaired source elaboration errors under the ordinary
profile. The plain algebraic audit and a one-name diagnostic crossed its
4.5 GiB RSS ceiling during import mapping while MemAvailable stayed above
8.59 billion bytes. Module-mode import reduced RSS, but Lean prohibits the
standard named axiom command in that mode; this restriction was respected.
Those measured failures led to the separately approved one-use audit allowance
described above, not an automatic retry or a general profile expansion. Failed source checks and their receipts remain historical evidence;
none is included as an accepted tuple. Some accepted modules retain harmless
unused-simp or unused-section-variable warnings.

The inherited runner hashes only source under its current directory. Frozen
S6 imports therefore have separate external qualification against their
accepted restored S5B source/configuration/artifact manifests. A first runtime
attempt exposed Lean's package-prefix resolution rule: it selects the first
`RequestProject` root, rather than falling through per missing file. The v1
file-search assumption and failed import receipt are retained.

The corrected v2 qualification verifies precisely 18 external project sources,
3 configuration files and 198 artifact/sidecar entries. Exactly those artifact
paths are exposed by symlinks to the already accepted frozen bytes, with no
source or artifact copies and no S6 changes. It verifies actual first-package
resolution, exact symlink targets and absence of shadowing before and after
the algebraic consumer/audit. The initial consumer's pre/post record is
explicitly a transcription of the observed tool stdout; the audit pre/post
records are captured directly. Source acceptance and runtime resolution are
recorded as separate facts.

The [exact cohort manifest](../verification/ARCHIMEDEAN_LITERAL_CHART_2026-10-06.json)
binds every accepted source, recursive input, artifact, receipt, log and guard.
Its SHA-256 is `0299f45aef050e2f6aaf2f68aafe8fd666edd8da7ce3c38d7719f6494f5d5e5d`.
The three successful audits print the exact declaration types and hypotheses:

- [ChartLocalAudit: 36 closures](../verification/focused-runs/ChartLocalAudit-20261006T015652.log)
- [PolynomialAnalyticAudit: 44 closures](../verification/focused-runs/PolynomialAnalyticAudit-20261006T020146.log)
- [AlgebraicFibresAudit: 32 closures](../verification/focused-runs/AlgebraicFibresAudit-20261006T021221.log)

The single approved algebraic audit completed at 02:13:21.965 UTC. It used
6,271,655,936 bytes peak RSS under its exact 6 GiB ceiling; its minimum sampled
MemAvailable was 8,289,521,664 bytes. It ran for approximately 60 seconds and
its owned process group fully drained. The one-use allowance is consumed.
All other accepted modules used the ordinary 4.5 GiB profile. The ordinary
wrapper's SHA-256 remains
`847e4bdb7a1aacfb6f63ff52315295d60cd989791b3fb2a3018d4a1ff3ecc0dd`.
All earlier failed attempts and the separate authorization/resource record
remain preserved; they are not substituted for accepted checks.

## 7. Precise open obligations

- Remove redundant local implicit parameters and construct analytic point
  charts for the actual affine complex fibres, then prove transition and
  global atlas compatibility and analytic compactness.
- Analytify the actual coefficient line, its holomorphic transition functions,
  the specified Hermitian metrics and conjugation data.
- Glue the local operators and pairings into the literal global smooth
  Dolbeault/current complexes and the conjugation-fixed adelic product. This
  checkpoint does not yet bundle even the local scalar formulas as a graded
  cochain/current complex.
- Construct the actual integral/algebraic comparison and integration/residue
  trace compatibility, retaining integral torsion separately.
- Prove geometric adjoints, closed range, harmonic reduction, spectral cutoffs,
  determinant transport for those cutoffs, regularization and Quillen comparison.

The existing finite Hermitian result remains a finite foundation with its
published ordering and supplied-spectral-data qualifications. The thetaH0,
thetaH1 and thetaH2 definitions, accepted finite/S6 sources and Claude's
CUBE/MUM work are unchanged. No Stage-1-P, BMY, singular degeneration,
replacement cohomology, analytic-torsion construction or DRR normalization
claim is made. Nothing is merged into main.
