# Jorgenson end-to-end gap audit by dependency bisection
2026-10-12 — existing branch jorgenson/branch, baseline 174888fbd0157a2bdd61bb89769e763b7e45f550.

## Verification method and evidence boundaries

This was a **source/receipt/dependency bisection**, NOT a compiler bisection.
No Lean, Lake, CI or Actions were run, and no branch was created.
Repo toolchain: Lean 4.28.0; pinned Mathlib v4.28.0,
manifest mathlib commit 8f9d9cff6bd728b17a24e163c9402775d9e6a365.

Observed repository inventory: 130 RequestProject/Jorgenson/*.lean modules,
55 verification/jorgenson-*/summary.json files. A receipt is valid ONLY for
its particular source closure and SHA, not for every module or later draft.

The completed square spectrum-to-Mellin backbone has focused receipts:
- verification/jorgenson-square-theta-fe-pair-20261012/summary.json
- verification/jorgenson-square-theta-completed-mellin-20261012/summary.json
- verification/jorgenson-square-zeta-regularization-20261012/summary.json
- verification/jorgenson-square-spectral-zeta-dirichlet-20261012/summary.json

The active ForwardSquareSpectralZetaDirichlet.lean and
ForwardSquareZetaRegularization.lean Git blobs match the original accepted
producer commits fbe3a1118992 and 18077ceae584 respectively.

The historical checked square **derivative-to-unevaluated finite part** is
archived in docs/Jorgenson/inactive-checkpoints-20261012/square-derivative/
accepted03, source SHA256 1d9a130012d396ca75fc61c92fe0b56921516768f821602dd774aa884c1afcae.
It is NOT the newer active ForwardSquareMellinDerivative.lean source and
cannot confer validation on the latter.

## Branch A — scalar square torus, reverse bisection

TARGET (source-only):
ForwardSquareOriginalSpectralDeterminantEta.squareZetaRegularizedDeterminant_eq_eta
   := determinant of original square scalar Laplacian equals |eta(i)|^4.

(1) SOURCE-ONLY: ForwardSquareOriginalSpectralDeterminantEta.lean
    consumes ForwardSquareCompletedMellinFinitePartEta.lean and
    active ForwardSquareMellinDerivative.lean.
(2) SOURCE-ONLY: ForwardSquareCompletedMellinFinitePartEta.lean
    consumes original square Epstein first limit and complex Gamma derivative.
(3) SOURCE-ONLY: ForwardSquareEpsteinFirstKroneckerLimit.lean and
    ForwardSquareEpsteinSpectralDirichletBridge.lean
    consume original lattice-to-zeta row decomposition and index comparison.
(4) SOURCE-ONLY: ForwardSquareEpsteinLatticeEvenSplit,
    ForwardSquareEpsteinLatticeSummable,
    ForwardSquareEpsteinOriginalRowSplit,
    ForwardSquareEpsteinZetaRowIdentification,
    ForwardSquareEpsteinOriginalSpectrumIndex,
    ForwardSquareCompletedMellinEpstein.
(5) FIRST UNVERIFIED LEAVES: the independent analytic producers
    ForwardKroneckerRowKernel, ForwardKroneckerRowIntegral,
    ForwardKroneckerGammaFactor, ForwardKroneckerRationalRow,
    ForwardDedekindEtaLogProduct,
    ForwardKroneckerLambertLogProduct, and the independent
    lattice/Fubini parity producer ForwardSquareEpsteinLatticeEvenSplit.
    None has an accepted focused kernel receipt identified in the branch.
(6) CHECKED BACKBONE: original geometric Fourier spectrum, unique
    scalar zero mode, heat trace, completed theta Mellin and
    positive spectral Dirichlet equality on Re(s)>1.

This is the **minimal proof-certification cut** for the square scalar
specialization. A mathematically plausible source file (even with no
"sorry") is not a checked Lean proof. The candidate chain should not
be imported as a known theorem until its earliest independent leaves
and their transitive dependents pass ordinary focused checks.

Actual mathematical first Kronecker constants in the drafts:
E_sq(s)-pi/(s-1) -> 2*pi*gamma-2*pi*log2-4*pi*log|eta(i)|.
F(1)-1=gamma-log(4*pi)-4*log|eta(i)|.
Z_sq'(0)=-4*log|eta(i)|; det'(Delta_sq)=|eta(i)|^4.
They are not yet source-hash-certified.

Pinned-API correction: an earlier suspicion that the
ForwardKroneckerGammaFactor call
  h.comp (h := fun p => p - 1/2) 1 ...
is inherently invalid was withdrawn. Mathlib v4.28.0 permits
the implicit "h" composition function and itself uses the explicit
point argument pattern (see Mathlib/NumberTheory/Harmonic/GammaDeriv.lean
and Mathlib/Analysis/Calculus/Deriv/Comp.lean). Without elaboration,
there is NO confirmed compiler error at this line. No speculative
compile failure is counted as a proven gap.

## Branch B — arbitrary elliptic modulus / genuine Section 8 anchor

CHECKED: Fourier differential expression and actual complex-quotient
closed scalar Laplacian / spectral modes; square theta heat/Mellin chain.
SOURCE-ONLY: the square eta(i) determinant as above.

MISSING ORIGINAL-OBJECT PRODUCERS:
- Kronecker/eta spectral determinant for every tau=a+i*b with b>0,
  with eigenvalues 4*pi^2 |m*tau-n|^2 / b^2, the appropriate
  metric/area normalization and exact zero mode.
- The genuinely character-twisted small-eigenvalue asymptotic
  (paper Proposition 8.1), theta derivative/discriminant constant,
  and scalar-versus-spin/Quillen operator normalization.
- An actual elliptic a(1)=0 anchor for Theorem 8.2, not a free
  field in a constant structure or just the tau=i specialization.

## Branch C — actual compact family and theta/spin transport

CHECKED ANALYTIC CONSUMER: the focused arbitrary-genus
finiteTheta_one_node_tendsto producer and its summability/coercivity/
polarization prerequisites. It is an analytic theorem with explicit
Schur, positivity, shift and coefficient-convergence hypotheses.

SOURCE-ONLY ORIGINAL-GEOMETRIC LOCAL INPUT:
ForwardHyperellipticNodalGeometry, AffineJacobian, InfinityChart,
ChartOverlapEquiv, HolomorphicDifferentials,
EllipticNormalizationInfinityChart, HyperellipticAPeriods and
HyperellipticCentralAPeriodAnchor. Those construct explicit
curve equations/chart coefficients and the t=0 numerical A-integral.

MISSING PRODUCERS AT THE FIRST GEOMETRIC CUT:
1. Proper/smooth compact analytic family from the explicit affine
   and infinity charts, including the actual node smoothing.
2. Transport of an INTEGRAL symplectic A/B homology basis on smooth
   fibres, true cycle integrals and globally normalized differentials.
3. Fay B-period logarithmic coefficient AND finite period shift,
   with the corrected local plumbing coordinate, positivity/Schur
   block and a comparison to the theta theorem's matrices.
4. Actual even spin characteristic marking and its degeneration;
   raw theta[0] or bielliptic quotient period matrices do not
   automatically give the paper's transported characteristic.

The literal central t=0 integral i*pi does NOT prove the period of
the smoothed compact fibre converges to it.

## Branch D — matched scalar/spin spectral degeneration

FIRST MISSING PRODUCERS: genuine geometric operator families on the
plumbed compact surfaces; collar parametrix and uniform heat-trace
bounds; the small-eigenvalue and zero-mode analysis; zeta continuation
and derivative convergence at zero for BOTH scalar and spin
operators with consistent determinant normalizations.

The checked finite theta limit does not imply the scalar/spin
determinant asymptotics (paper Theorems 3.11/3.12). Restrict to
NONSEPARATING irreducible nodes: the previously documented
separating-node log-log formula is not a universal substitution.

## Branch E — Quillen/Faltings and sphere/base normalization

Local SOURCE-ONLY:
ForwardOriginalJacobiThetaMetricDescent and
ForwardOriginalJacobiGaussianCurvature derive theta automorphy and
a local Gaussian Hessian / theta-line degree-one density.
These do NOT identify the original Quillen determinant line.

MISSING GLOBAL GEOMETRIC PRODUCERS:
- Canonical determinant-of-cohomology / Pic^(g-1) theta-line
  isomorphism on the ORIGINAL Jacobian.
- Genuine Quillen local-family-index curvature and equality with
  the canonical Faltings curvature (paper 7.2-7.4).
- Original Green/residue insertion and Serre-duality metric
  normalization plus comparison in ONE common frame with 2*pi factors.
The source in Archimedean/DeligneConstant_Lemma3 stores desired
MetricRelations as INPUT FIELDS; algebra from those fields is not a
proof of the canonical metrics or their comparison.

The separate genus-zero BASE CONSTANT also remains missing:
original P1 scalar/spin spectra, spherical eigenvalue multiplicities
n(n+1), 2n+1, their genuine continued zeta derivative and the
Faltings/Quillen residue and scale comparison (paper Theorem 6.3).
A free zeta-derivative constant in A0SpectralData is not its producer.

## Branch F — genus recurrence and final DRR/paper theorem

The universal a(g) recurrence Theorem 3.13 needs the genuine
irreducible one-node equality combining theta, scalar and spin
limits; it additionally needs the genuine elliptic a(1)=0 anchor.
The conditional recurrence/constant algebra in
Archimedean/DeligneConstant_Lemma2 is a CONSUMER.

Original Deligne/Mumford/Quillen metric identity (Theorems 1.2, 9.2)
still requires canonical isomorphism and correct metric conventions
on the exact original lines. DeligneConstant_Lemma4's
DeligneQuillenData.quillen_id is an INPUT EQUATION, not a producer.
The sign/dual-metric convention in Section 9 remains a separate
comparison to settle before declaring an exact isometry.

## Minimal next bisection actions (no work claimed to be checked here)

1. If Lean checking is later authorized: focused, source-hash-bound
   individual checks of earliest square analytic leaves: Gamma/Gaussian
   integral; Gamma derivative; cotangent row; eta Lambert/log product;
   then independent lattice-Fubini, row convergence, spectral index,
   first limit, Mellin derivative and eta determinant, in this order.
   Do not run broad lake build as a first diagnostic.
2. In parallel mathematical development: choose one original compact
   NONSEPARATING family, finish integral marking/period/characteristic
   transport, and attach the already checked arbitrary-genus theta
   estimate; do not duplicate the checked theta Gaussian lemmas.
3. Produce matched scalar/spin family determinants, the general
   elliptic twisted anchor and the genus-zero spectrum.
4. Finish canonical Quillen–Faltings/DRR metric comparison using
   original lines/maps and checked Faltings Green/residue producers.

Status: square specialization has a full SOURCE-LEVEL candidate route
but not new verified proof receipts; paper-level Jorgenson/DRR remains
open on independent geometric and spectral branches.
