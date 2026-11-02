# Jorgenson iteration — square determinant/eta and central A-period

Date: 2026-10-12. Target: existing jorgenson/branch.

**No branch creation, Lean/Lake compilation, new CI/Actions job, or
kernel axiom audit in this iteration.** All new active Lean files below
are **UNCOMPILED SOURCE-LEVEL PROOF CANDIDATES**. They are not covered by
the existing historical accepted square spectral Dirichlet or
square-derivative source receipts.

## 1. Actual constructed square scalar spectral determinant

New active source files:

1. RequestProject/Jorgenson/ForwardSquareMellinScaleDerivative.lean
2. RequestProject/Jorgenson/ForwardSquareCompletedMellinFinitePartEta.lean
3. RequestProject/Jorgenson/ForwardSquareOriginalSpectralDeterminantEta.lean

No new definition of an eta-valued determinant replaces the ORIGINAL
definition. The endpoint still uses the existing

    squareRegularizedZeta(s)
    squareCompletedMellin(s)
    squareCompletedFinitePart
    squareZetaRegularizedDeterminant = exp(-deriv squareRegularizedZeta 0)

and the previously constructed actual original Epstein square lattice
E_sq(s), its Dirichlet/spectral index bridge and the row limit.

The actual analytic scale is G(z)=pi^(-z)*Complex.Gamma(z).
The new derivative producer computes, from Mathlib's genuine
hasDerivAt_Gamma_one,

    G(1) = 1/pi
    G'(1) = -(log(pi)+EulerGamma)/pi.

The checked square spectral Dirichlet producer and the new
original-index Epstein bridge establish, as source-level candidates
for the new dependency chain, that on real s>1

    Lambda_sq(s) = G(s)*E_sq(s),

with eigenvalue scaling 4*pi^2 but theta Mellin scaling 4*pi.

The independently constructed real first Kronecker limit is

    E_sq(s) - pi/(s-1)
      -> 2*pi*EulerGamma - 2*pi*log(2) - 4*pi*log|eta(i)|.

The new key algebraic producer, valid for every real s>1, is

    Lambda_sq(s)-1/(s-1)
      = G(s)*(E_sq(s)-pi/(s-1))
        + pi*(G(s)-G(1))/(s-1).

As s approaches one from the right, the two genuine limits give

    lim [Lambda_sq(s)-1/(s-1)]
      = G(1)*[2*pi*EulerGamma-2*pi*log2-4*pi*log|eta(i)|]
        + pi*G'(1)
      = EulerGamma - log(4*pi) - 4*log|eta(i)|.

Independently, the ALREADY CONSTRUCTED entire Mellin regular part
supplies the unconditional complex-neighborhood limit

    Lambda_sq(s)-1/(s-1) -> squareCompletedFinitePart.

Uniqueness of the two limits gives the desired value of the ACTUAL
constructed finite part. It is NOT set by definition or supplied as
a record field.

The existing original square zeta derivative identity is

    Z_sq'(0) = squareCompletedFinitePart
               - EulerGamma + log(4*pi),

so the new source endpoints are

    Z_sq'(0) = -4*log|eta(i)|,
    squareZetaRegularizedDeterminant = |eta(i)|^4.

The last equality uses Mathlib's genuine eta_ne_zero theorem on the
upper half plane, Real.exp_log of its positive norm, and the actual
existing determinant definition exp(-Z'(0)). This is the ordinary
EUCLIDEAN square scalar Laplacian with exactly one zero mode removed.
It is NOT yet the general tau elliptic eta determinant, a Dolbeault
or Quillen metric comparison, or the canonical paper-level isometry.

Independent numerical normalization sanity check (not a Lean proof):

    eta(i)            = 0.768225422326056659002594179576...
    FP(E_sq)          = 2.58498175957925321706589358738...
    squareFinitePart  = -0.899120301072086001754610725174...
    Z_sq'(0)          = 1.05468828099567193061676877901...
    determinant       = 0.348300982421419214796061565081...
    eta(i)^4          = 0.348300982421419214796061565081...

## 2. Actual genus-two vanishing-cut local A-period anchor

New active source:

    RequestProject/Jorgenson/ForwardHyperellipticCentralAPeriodAnchor.lean

For the existing literal original family

    C_t : y²=(x²-t)(1-x²)(4-x²),

the already defined theta-substituted vanishing A-integrand is

    W(t,theta) =
      1/sqrt((1-t sin²(theta))*(4-t sin²(theta))).

At the EXACT central parameter t=0, W=1/2 for every theta.
The literal interval integral in the existing producer then gives

    centralCycleMagnitude(0) = 2 * integral_{-pi/2}^{pi/2} (1/2)dtheta
                             = pi
    centralA0(0) = i*pi.

Combined with the true node-normalization branch residues ±1/2,
this fixes the formally normalized third-kind residue values

    Res(P_plus)=1/(2*pi*i), Res(P_minus)=-1/(2*pi*i).

These are concrete local normalization data, not a claim about the
actual nonzero-parameter A-cycle limit. Continuity as t→0,
proper family gluing, integral symplectic marking, logarithmic
B-period and spin characteristic transport are still open.

## 3. Remaining original-object tasks

A. Finish general elliptic tau spectral determinant. The current
   η(i)^4 result concerns the Euclidean SQUARE scalar torus only.
   Produce the actual arbitrary complex-torus Kronecker limit with
   its metric/area and Dolbeault-vs-scalar normalizations; do not
   silently substitute the square special case for this theorem.

B. Attach checked theta degeneration to the compact genus-two family:
   prove actual proper/analytic gluing, nonzero-parameter periods on
   a continuously chosen integral symplectic basis, the Fay
   coefficient/finite shift in the B-period and the actual
   transported even theta characteristic. The A-period at t=0
   alone is not enough.

C. Canonical Quillen/Faltings curvature and metric comparison:
   identify determinant of cohomology and theta line on the
   original Picard family, prove the genuine family local-index
   curvature and compare it with the Green/residue/Serre-normalized
   Faltings metric on the same line. Evaluate the ratio on a
   common original fibre with all 2*pi factors. The existing
   Jacobi Gaussian local Hessian/degree-one normalization is only
   a local theta input, not this global comparison.

## 4. Verification/provenance boundary

The source-import graph for all four new modules was inspected
against the current branch tree, and no missing project-local import,
explicit sorry, admit or new axiom declaration was found. This is
only a static inspection; it does NOT prove the Lean elaboration or
tactics succeed, and does not supersede a future ordinary-import
kernel/axiom audit on the exact new source hashes.

Historical accepted square derivative and Dirichlet receipts are
source-hash-specific and were not re-run or transferred to newer code.
