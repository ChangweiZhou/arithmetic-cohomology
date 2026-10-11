# Jorgenson forward iteration 5 — sharp Gaussian normal tail (2026-10-11)

Based on commit 19d460d on jorgenson/forward-deligne-20261011. Jorgenson manuscript (May 30 2019), Section 2. Do not duplicate reverse-agent heat, spin, Quillen, or Mellin work.

## Mathematical theorem

Write Im Omega = [[a, a*d],[a*d, a*d^2 + kappa]] with a,kappa>0, and let
 S_n = sum_(m in Z) exp(pi*i*(m^2*B+2*m*n*c+n^2*w)).
By the previous real Gaussian/complex theta norm identity,
 |S_n| <= C(a)*exp(-pi*kappa*n^2),
 C(a)=2/(1-exp(-pi*a)).
For integers N,j>=0,
 (N+1+j)^2=(N+1)^2+(2*N+3)*j+j*(j-1)
            >= (N+1)^2+(2*N+3)*j.
Thus with E_N=exp(-pi*kappa*(N+1)^2),
q_N=exp(-pi*kappa*(2*N+3)) in (0,1),
 sum_(j>=0) exp(-pi*kappa*(N+1+j)^2) <= E_N/(1-q_N).
Apply to both signs of the normal index to obtain the sharp complex
Fourier-Jacobi tail

 |sum_(|n|>N) S_n|
   <= 2*C(a)*exp(-pi*kappa*(N+1)^2)
               / (1-exp(-pi*kappa*(2*N+3))).

At N=0 the actual double theta series differs from its zero normal slice by

 |Theta_2(0,Omega) - jacobiTheta_2(0,B)|
   <= 4*exp(-pi*kappa) /
        ((1-exp(-pi*a))*(1-exp(-3*pi*kappa))).

This retains Gaussian, not just geometric, decay in the truncation N.
For a=1.1,kappa=1.3,N=4 the new bound is 1.878267e-44, compared to
the previous bound 5.687453e-9 (an improvement by 3.028032e35).

## Proof infrastructure and boundaries

RequestProject/Jorgenson/ForwardNormalTail.lean:
  exact consecutive-square growth, normal geometric domination,
  the genuine positive Gaussian tail tsum, evenness.
RequestProject/Jorgenson/ForwardThetaTail.lean:
  norm comparison of positive and negative complex outer theta tails,
  and the sharp two-sided estimate.
RequestProject/Jorgenson/ForwardThetaRemainder.lean:
  sum-over-Z decomposition into its zero, positive, and negative modes
  via pinned Mathlib tsum_of_add_one_of_neg_add_one, yielding the
  full theta versus normalization theta comparison.

All three files are source-level Lean proof drafts. They contain no
sorry/admit/new axiom, but HAVE NOT BEEN LEAN-COMPILED. The local
runtime lacks lean/lake and cannot fetch toolchains over network.
Prior forward modules also remain uncompiled; do not misrepresent
the combined chain as kernel-certified. No GitHub Actions used.

Pinned Mathlib rev: 8f9d9cff6bd728b17a24e163c9402775d9e6a365.
Used API: summable_geometric_of_lt_one; tsum_geometric_of_lt_one;
Real.exp_nat_mul; tsum_of_norm_bounded; tsum_of_add_one_of_neg_add_one;
pinchingSlice_norm_le from the prior forward source.

## Executed verification

Re-executed the previous numerical audit: 527/527 checks passed.
New mpmath 55-digit audit: 1810/1810 checks passed. This includes
810 consecutive-square inequalities, 810 pointwise exponential
bounds, 90 real tails, 90 complex theta tail checks and 10 full
theta-minus-normalization checks. Numerical checks cannot certify Lean
elaboration.

## Remaining meeting gate

Run focused Lean compilation in dependency order and print axioms,
then tensorize to arbitrary transverse genus, connect to the ACTUAL
Fay plumbing-period expansion and spin/theta characteristic, and
transport the zero-mode comparison into the J2.4 theta-volume
asymptotic. Separating nodes and vanishing theta constants remain
distinct cases. Reverse agent owns signed spectral/Quillen work.
