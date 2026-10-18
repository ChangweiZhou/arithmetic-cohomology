# Jorgenson forward iteration 6: theta-normalized metric logarithm

2026-10-11, starting checkpoint 5f8b83d on jorgenson/forward-deligne-20261011.
The sharp Gaussian-tail milestone was already published in 9a59154
and repaired in 5f8b83d; this iteration does NOT duplicate those commits.

## Concrete target and mathematical proof

The forward work already constructed the true, absolutely summable genus-two
complex theta sum Z and a nonzero normal genus-one theta z0, satisfying
|Z-z0|<=eps(a,k), where

 eps(a,k) = 4 exp(-pi*k)/[(1-exp(-pi*a)) (1-exp(-3*pi*k))].

With Im Omega = [[a,ad],[ad,ad^2+k]], a,k>0, the determinant is a*k.
Jorgenson (1.2) at theta argument zero is the squared norm

 N_Omega = sqrt(a*k)|Z|^2,   N_B = sqrt(a)|z0|^2.

When z0 != 0 and 2 eps(a,k)<=|z0|, the actual metric bound is

 | -log N_Omega + log N_B + (1/2)log k |
       <= 4 eps(a,k)/|z0|.                                     (Metric)

This is NOT an extra analytic assumption: apply log(t)<=t-1 to
|Z|/|z0| and its reciprocal, using | |Z|-|z0| |<=eps and
eps<=|z0|/2. Thus |log|Z|-log|z0||<=2eps/|z0|.
The square of the theta norm contributes the factor 2; the
sqrt(det Im Omega) contributes -(1/2)log k. The theorem is a
genuine consequence of the earlier Fourier-Jacobi error, not a
rebranding of the desired asymptotic as a hypothesis.

## Family-level consequence (conditional on genuine Fay geometry)

For an actual one-node family satisfying Jorgenson Proposition 2.2:
 B_tau=B0+O(tau), k_tau=T/(4pi)+c_*+O(|tau|),
 T=-log|tau|^2 -> infinity,
 c_*=Im c - (Im b)^T (Im B0)^-1 (Im b).
Together with transverse theta stability, the bound implies
 -log N_tau = (1/2)log(4pi/T) -log N0
             -2pi c_*/T + O(T^-2+exp(-T/4)),
provided the limiting zero-characteristic theta is nonzero.

The source paper's separating-node and theta-characteristic questions
remain outstanding. This checkpoint does NOT prove the actual period
map asymptotic, spin transport, or the full Theorem 2.4/3.13.

## Implementation and verification

New file RequestProject/Jorgenson/ForwardThetaMetricLog.lean drafts:
* a logarithmic secant inequality from log t <= t-1;
* a small-relative-error bound on |log x-log y|;
* the sqrt-determinant metric identity;
* the nonnegative analytic radius from the sharp normal Gaussian tail;
* the final actual complex-theta metric log consumer.

No new axiom/sorry/admit declarations. The current runtime does not
contain lean or lake or Mathlib, so these are UNCOMPILED Lean proof drafts,
not kernel-verified declarations. The exact Mathlib API signatures for
log_mul, log_div, log_le_sub_one_of_pos, log_sqrt and
abs_norm_sub_norm_le were checked against pinned Mathlib source.

Reproducible local mpmath audit: 424/424 high-precision numerical checks
passed: theta error 120, normalized metric logarithm 120,
scalar logarithmic stability 180, first plumbing correction 4.
No GitHub Actions used.

NEXT: compile the forward chain against Lean 4.28.0 pinned Mathlib,
prove the geometric Fay period-family producer and nonvanishing/spin
characteristic transport. Keep reverse agent's spectral/Mellin branch separate.
