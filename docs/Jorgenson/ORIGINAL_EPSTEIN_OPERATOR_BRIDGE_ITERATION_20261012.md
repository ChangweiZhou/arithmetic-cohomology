# Jorgenson: original square Epstein/operator bridge (2026-10-12)

Target: existing jorgenson/branch. No new branch, Lean compilation,
CI/Actions job, or kernel axiom audit.

All new Lean files in this iteration are UNCOMPILED SOURCE CANDIDATES,
not accepted kernel proofs. The historical accepted square
spectral-Dirichlet producer is not modified.

## Original lattice-to-spectrum proof chain

1. ForwardSquareEpsteinLatticeEvenSplit.lean
   * Symmetric Fubini decomposition over the genuine Z×Z lattice,
     preserving the zero mode and both positive/negative half-lattices.
2. ForwardSquareEpsteinOriginalRowSplit.lean
   * Defines the literal inverse-quadratic lattice kernel E_square,
     not a new definition of the target zeta/Gamma/eta expression.
   * Identifies positive integer rows with the independently
     constructed genuine real Kronecker residual plus continuum integral.
3. ForwardSquareEpsteinLatticeSummable.lean
   * Derives absolute convergence of the original Z² kernel for s>1
     from actual p-series domination and the genuine residual and
     Gamma/Gaussian continuum summability.
   * Supplies the formerly explicit intermediate Fubini hypothesis.
4. ForwardSquareEpsteinZetaRowIdentification.lean
   * Converts the genuine zero row to 2*zeta_R(2s).
   * Converts the genuine integrated rows to the Gamma quotient
     times zeta_R(2s-1).
   * States E_square(s) equals the separately constructed
     Kronecker row expression, with no arbitrary coefficient fields.
5. ForwardSquareEpsteinOriginalSpectrumIndex.lean
   * Constructs a true index equivalence between the positive Fourier
     spectrum of the original complex-torus Laplacian and
     the punctured integer lattice.
   * Derives the eigenvalue 4*pi²*(m²+n²) and its power scaling.
6. ForwardSquareEpsteinSpectralDirichletBridge.lean
   * Applies the prior checked original-operator Dirichlet theorem,
     punctured reindexing, and power scaling to connect
     squareRegularizedZeta(s) to E_square(s) for real s>1.
7. ForwardSquareEpsteinFirstKroneckerLimit.lean
   * Transfers the row/zeta/Gamma/eta finite-part calculation
     to the genuine original square Epstein series.
8. ForwardSquareCompletedMellinEpstein.lean
   * Attaches the true square completed theta Mellin function by
     Lambda_square(s)=pi^(-s)*Gamma(s)*E_square(s) for real s>1.
   * Distinguishes the 4*pi² eigenvalue from the 4*pi Mellin scale.

The source ForwardKroneckerGeneralContinuumScaling.lean was also
extended with an exact positive half-line integral Gamma identity,
and that producer is reused by the lattice summability source.

These are mathematical source proof candidates, not asserted Lean
kernel-check results. They must be checked individually in a future
authorized focused compilation.

## Exact analytic normalization and remaining final constant step

The original square Epstein first limit is

  E_square(s) = pi/(s-1) +
    2*pi*EulerGamma - 2*pi*log(2) - 4*pi*log|eta(i)| + o(1).

For the actual Gamma factor G(s)=pi^(-s)*Gamma(s),

  G(1)=1/pi,
  G'(1)=-(EulerGamma+log(pi))/pi.

Since Lambda_square(s)=G(s)*E_square(s), its finite part at one is

  squareCompletedFinitePart =
    EulerGamma-log(4*pi)-4*log|eta(i)|.

The independently constructed square zeta derivative formula is

  squareZeta'(0)=squareCompletedFinitePart-EulerGamma+log(4*pi),

so the target original square determinant normalization is

  squareZeta'(0)=-4*log|eta(i)|,
  det'(Delta_Euclidean_square)=|eta(i)|^4.

IMPORTANT: the analytic product/derivative-at-the-pole lemma
transferring the first real Kronecker limit to the actual
squareCompletedFinitePart has NOT yet been built as an accepted
Lean endpoint. The subsequent eta-valued determinant theorem
must use it and the source-bound checked derivative audit;
neither should be claimed kernel proved by these new files.
The general elliptic d-Laplacian and spin/Quillen anchor has
additional convention comparisons beyond this square scalar result.

## Additional original-object geometry

ForwardEllipticNormalizationInfinityChart.lean constructs the
central elliptic normalization's distinct degree-four infinity atlas:

  E: v²=(1-x²)(4-x²),
  u=1/x, w=v/x²,
  w²=(u²-1)(4u²-1).

The actual holomorphic/third-kind differentials transport as

  dx/v -> -du/w,
  dx/(xv) -> -u du/w.

The coefficient agrees with the smooth genus-two infinity coordinate
w=y/x³ whenever y=xv away from the node. This is a local geometric
identification, not proper analytic global gluing, marked homology,
a Fay period comparison, or theta spin-characteristic transport.

ForwardOriginalJacobiGaussianCurvature.lean calculates the
second derivative of the real Gaussian in the original
elliptic squared theta metric:

  G_b(y)=-2*pi*y²/b,    G_b''=-4*pi/b.

Thus the local Chern density is -G_b''/(4*pi)=1/b,
the degree-one theta-line normalization. This does NOT
supply the canonical Quillen determinant-line curvature,
Faltings/Green/residue metric, or a global isometry.

## Strict next original-object cuts

* Actual Mellin finite part: prove the Gamma product-limit
  against the true pole-subtracted Epstein function and identify
  the actual entire Mellin finite value at s=1; then evaluate
  the original square spectral determinant and reconcile
  paper d-Laplacian conventions.
* Compact geometry: genuine proper analytic plumbing family,
  fixed integral symplectic marking, normalized periods,
  Fay logarithmic constant, and spin-characteristic transport.
* Quillen/Faltings: original determinant/theta line
  identification, family local-index curvature, Green/residue
  insertion and Serre duality, plus a common-fibre
  2*pi-normalized metric comparison.

No full paper/DRR theorem is declared complete. Verification
receipts remain valid only for their original accepted source bytes.
