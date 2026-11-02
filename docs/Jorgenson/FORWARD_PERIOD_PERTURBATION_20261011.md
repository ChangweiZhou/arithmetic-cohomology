# Jorgenson forward iteration 8 — quantitative stability under Fay-period errors

Date: 2026-10-11. Base: jorgenson/forward-deligne-20261011@c78d7b3.
Reference: Jorgenson's May 30, 2019 manuscript, Proposition 2.2 and Theorem 2.4.

## Critical-path delta

Previous forward work supplies actual genus-two theta infinite series, a sharp Gaussian normal-mode tail, the theta-norm logarithm, and an explicit period MODEL
  Im Omega_model(T) = [[a, a*d], [a*d, a*d^2 + kappa_T]].
Fay Proposition 2.2 only identifies the actual plumbing-period matrix with this model up to O(tau). This iteration proves the mathematical perturbation estimates needed to transfer to the actual family, and drafts source-level Lean proofs for the key real algebra. It does NOT prove Fay's geometric theorem or silently assume that the model equals the actual period.

## 1. Constructive coercivity

For m,n real, Q(m,n)=a*(m+d*n)^2+kappa*n^2. The elementary exact identity
  2*(m+d*n)^2+(1+2*d^2)*n^2-(m^2+n^2)=(m+2*d*n)^2>=0
gives
  Q(m,n) >= lambda*(m^2+n^2),
  lambda = a*kappa/[2*kappa+a*(1+2*d^2)] > 0.          (1)

For real symmetric entry perturbations r,s,t, each abs value <=delta,
  |r*m^2+2*s*m*n+t*n^2|<=2*delta*(m^2+n^2).          (2)
If delta<=lambda/4, every interpolation between the model and the
perturbed imaginary period retains >=lambda/2 times m^2+n^2.

## 2. Full infinite theta-series Lipschitz bound (mathematical)

Let E be a symmetric complex 2x2 period error with
|E_11|,|E_12|,|E_22|<=delta<=lambda/4. Along Omega_s=Omega_model+s E,
the imaginary quadratic form remains >=lambda/2*(m^2+n^2).
Integrating the derivative of the complex exponential gives
  |exp(pi*i*v^T(Omega+E)v)-exp(pi*i*v^T Omega v)|
   <= pi*delta*(|m|+|n|)^2*exp(-pi*lambda*(m^2+n^2)/2).
Write q=exp(-pi*lambda/2) and
  P=(1+q)/(1-q),
  U=2q/(1-q)^2,
  V=2q*(1+q)/(1-q)^3.
Because n^2>=|n| for integers, summing the bound over Z^2
using geometric-series moment identities yields
  |Theta_2(Omega+E)-Theta_2(Omega)|
   <= pi*delta*M(q),    M(q)=2*V*P+2*U^2.           (3)
The sums are absolutely convergent; the finite-sum inequality passes to
the infinite sums. This is an explicitly mathematically PROVED estimate
but its complex exponential / infinite-lattice proof is NOT YET IN LEAN.

## 3. Exact determinant perturbation (Lean algebraic draft)

With D0=a*kappa and
  D1=(a+r)*(a*d^2+kappa+t)-(a*d+s)^2,
the exact identity is
  D1-D0=a*t+(a*d^2+kappa)*r-2*a*d*s+r*t-s^2.
Thus
  |D1-D0| <= delta*(a*(1+|d|)^2+kappa)+2*delta^2.  (4)
For eta=|D1-D0|/(a*kappa)<=1/2,
  |log D1-log D0| <= 2*eta.
This supplies the missing determinant normalization gate, in addition to
the complex theta stability (3).

## 4. Actual Fay family (requires geometric producer)

If the genuine curve plumbing theorem supplies delta_T <=
K*|tau|=K*exp(-T/2), and a common strictly positive coercivity lower
bound for large T, (3) immediately gives theta perturbation
O(exp(-T/2)). The normal Fourier-Jacobi error was only O(exp(-T/4)),
so this new perturbation does not change the leading logarithm or the
1/T correction of the previous period-model theorem.
Equation (4) similarly controls the metric determinant correction
by O(exp(-T/2)).

This defines a precise NONCIRCULAR consumer for a future proof of
Fay's plumbing-period expansion. Theta-characteristic transport and
vanishing theta constants remain separate.

## Verification and exact status

New source RequestProject/Jorgenson/ForwardPeriodPerturbation.lean
contains 10 sorry-free SOURCE-LEVEL proof drafts for the real quadratic
coercivity, explicit positive margin, imaginary coefficient bounds,
half-margin retention and determinant identity. These ARE NOT
Lean-compiled or kernel-certified. No Lean/Lake/Mathlib checkout
exists in this container, and direct GitHub DNS resolution fails.
No GitHub Actions were used.

The independent numerical audit passed 1000 tests: 200 each for
coercivity, coefficient error, retained positivity, complex theta
Lipschitz, and determinant bound, across arbitrary period real parts
and nonzero off-diagonal periods. Numerical success is not Lean proof.

Next: formalize the exponential segment inequality and infinite
two-variable lattice moment formula (3) in Lean, then attach the actual
geometric Fay period-matrix producer. Avoid reverse agent's
spin/heat/Mellin/Quillen path.
