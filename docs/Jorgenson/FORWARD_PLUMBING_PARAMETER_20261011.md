# Jorgenson forward iteration 7: exact plumbing parameter and first correction

Source: Jorgenson, May 30, 2019, Proposition 2.2, equation (1.2) and Theorem 2.4. Base: forward branch at 9bd0b03. Reverse branch untouched.

The previous forward branch established an actual genus-two theta double sum, absolute Fourier--Jacobi convergence and an explicit log theta metric comparison. This checkpoint supplies the missing finite-parameter model; it does not pretend to prove Fay's geometric period theorem.

Let T>0, Im(B)=a>0, Im(c)=a*d, Im(w0)=a*d^2+k0. Define w_T by increasing the imaginary part of w0 by T/(4*pi). The corresponding Schur complement is kappa_T=k0+T/(4*pi). Put u_T=4*pi*k0/T and suppose kappa_T>0.

The exact logarithmic identity is
  log(kappa_T) = -log(4*pi/T)+log(1+u_T).
When |u_T|<=1/2, the elementary estimate from the two Mathlib log secant inequalities gives
  0<=u_T-log(1+u_T)<=2*u_T^2.
Thus
  |log(kappa_T)+log(4*pi/T)-u_T|<=2*u_T^2.
This includes negative k0, unlike a positivity-only treatment.

Let Z_T be the genuine absolutely summable genus-two theta of this period model, z0 the genus-one Jacobi theta, and N_T=sqrt(a*kappa_T)*|Z_T|^2, N0=sqrt(a)*|z0|^2. Define
  eps(a,kappa)=4*exp(-pi*kappa)/((1-exp(-pi*a))*(1-exp(-3*pi*kappa))).
The previous sharp Fourier--Jacobi result, under explicit assumptions z0 nonzero and 2*eps(a,kappa_T)<=|z0|, yields
  |-log N_T+log N0-(1/2)log(4*pi/T)+(1/2)log(1+u_T)|
  <=4*eps(a,kappa_T)/|z0|.
The new model proves the first subleading correction as an exact finite-T inequality:
  |-log N_T+log N0-(1/2)log(4*pi/T)+u_T/2|
  <=4*eps(a,kappa_T)/|z0|+u_T^2.
Since u_T/2=2*pi*k0/T, this identifies the negative 2*pi*k0/T correction in -log N_T.

The Lean file has seven named theorem drafts including the exact Schur log identity, quadratic log bound, complex normal-period model, metric consumer and first correction. It adds no axioms, admits or sorries. All Lean proof terms are UNCOMPILED because no Lean, Lake or elan is present locally and the container cannot resolve github.com. No Actions were run.

Validation: 481 high-precision SymPy/mpmath checks passed, with positive and negative k0; prior local tests passed 1810 sharp-tail, 424 metric-log and 527 outer-series checks.

NEXT: compile the forward chain with Lean 4.28 and pinned Mathlib; prove Fay's actual plumbing period expansion and theta-characteristic transport, and connect quantitative period errors to this analytic model. Arbitrary transverse genus and vanishing limiting theta constants remain open. No claimed proof of Jorgenson Theorem 2.4 on actual families, nor of the paper's spectral/Quillen results.
