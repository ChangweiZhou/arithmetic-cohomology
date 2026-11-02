# Jorgenson forward iteration 2: quantitative theta degeneration (2026-10-11)

Branch: jorgenson/forward-deligne-20261011. Source: Jorgenson, May 30
2019 manuscript, equation (1.2), Proposition 2.2, Corollary 2.3,
Theorem 2.4. Common base: main@bfffb766. The reverse agent owns spin,
heat, Mellin, Quillen and Section 9; this agent owns the forward theta
and period inputs to Section 2.

## Mathematically proved: shifted Gaussian lattice bound

Let g>=1, A be a real symmetric matrix satisfying A>=lambda I with
lambda>0, and u be arbitrary in R^g. Put q=exp(-pi lambda/4) and
C_g(lambda)=((1+q)/(1-q))^g. Then

  sum over m in Z^g of exp(-pi (m+u)^T A(m+u)) <= C_g(lambda).   (L1)

Proof: choose an integer k so that r=u-k has each coordinate in
[-1/2,1/2], and reindex ell=m+k. For ell_j=0 the bound
(ell_j+r_j)^2>=|ell_j|/4 is immediate. For |ell_j|=N>=1,
(ell_j+r_j)^2 >= (N-1/2)^2 >= N/4, since
(N-1/2)^2-N/4=(N-1)(N-1/4)>=0. Therefore
(m+u)^T A(m+u)>=lambda sum_j |ell_j|/4.
Summing the majorant q^(sum_j |ell_j|) produces the product of g
ordinary geometric series, equal to C_g(lambda). In particular it
is UNIFORM in u, including shifts depending on the normal index.

For a centered cutoff R>=0, the same argument gives the tail

  sum over ||ell||_infty>R of exp(-pi (m+u)^T A(m+u))
   <= g * 2 q^(R+1)/(1-q) * ((1+q)/(1-q))^(g-1).          (L2)

## Mathematically proved: higher-genus Fourier-Jacobi remainder

For a complex symmetric positive imaginary period matrix write

  Omega=[B,c; c^T,w],     Im Omega=[A,b; b^T,t].
  d=A^-1 b,              kappa=t-b^T A^-1 b>0.

Completing squares gives for m in Z^g, n in Z:

  (m,n)^T Im Omega (m,n)=(m+n d)^T A(m+n d)+kappa n^2.  (S)

Absolute values of theta summands are corresponding real Gaussians.
Bound the sum in each nonzero n-mode using L1, then n^2>=|n|:

  |theta_(g+1)(0,Omega)-theta_g(0,B)|
   <= 2 C_g(lambda) exp(-pi kappa)/(1-exp(-pi kappa)).    (FJ)

This holds for ANY positive-definite period matrix satisfying A>=lambda I,
with arbitrary real period entries. No cusp heat theorem is imported.

## Mathematically proved: transverse stability and quantitative limit

For symmetric B_0 and B_1 with Im B_j>=lambda I, set delta equal
to the maximum absolute matrix-entry difference. Interpolate B_s
linearly; the imaginary part stays >=lambda I. The exponential mean
value integral and |m^T(B_1-B_0)m|<=g delta ||m||^2 yield

  |theta_g(B_1)-theta_g(B_0)| <= pi g delta S_g(lambda). (T)

Here v=exp(-pi lambda), P(v)=(1+v)/(1-v),
R(v)=2v(1+v)/(1-v)^3 and S_g(lambda)=g R(v) P(v)^(g-1).
This follows by summing m_j^2 v^(sum_i |m_i|), using
sum_(j>=1) j^2 v^j=v(1+v)/(1-v)^3.

Thus for a one-node family with transverse B_tau, limiting B_0
and Schur complement kappa_tau,

  |theta_(g+1)(Omega_tau)-theta_g(B_0)|
   <= pi g delta_tau S_g(lambda)
      +2 C_g(lambda) exp(-pi kappa_tau)/(1-exp(-pi kappa_tau)).  (Q)

Proposition 2.2 provides, on the fixed cut disc,

  Omega_tau=[B_0,a; a^T,(log tau)/(2pi i)+c]+O(tau).

With T=-log|tau|^2, A_0=Im B_0 and b_0=Im a,
the Schur constant is c_*=Im c-b_0^T A_0^-1 b_0, and

  kappa_tau=T/(4pi)+c_*+O(|tau|),    delta_tau=O(|tau|).

Therefore Q gives the ACTUAL analytic zero-characteristic theta limit

  theta_(g+1)(Omega_tau)=theta_g(B_0)+O(|tau|^(1/2)),

provided the geometric family has the Fay period asymptotic quoted in
Proposition 2.2. This is a mathematical implication of the period
expansion, not a Lean proof of period-map geometry.

When theta_g(B_0) != 0, the Schur determinant identity and Jorgenson
(1.2) imply, for the squared normalized theta norm N_tau,

  -log N_tau = 0.5 log(4pi/T)-log N_0
                 -(2pi c_*)/T+O(T^-2+exp(-T/4)).        (J2.4+)

The leading term is precisely the SINGLE NONSEPARATING logarithmic
factor in Theorem 2.4. The first correction is order 1/T; the theta
Fourier-Jacobi error itself is exponentially small.

## Essential scope corrections

1. This proof treats the unshifted zero-characteristic theta at z=0.
   Other half-integer characteristics require separate normal-mode
   analysis. If the limiting theta constant vanishes, the logarithmic
   formula J2.4+ cannot be used as written.
2. A separating node has a finite block-diagonal period limit.
   When limiting theta constants are nonzero, the normalized norm
   tends to a finite positive product. A universal log-log term
   cannot be charged to such a node. Any use of Theorem 2.4 must
   distinguish separating from nonseparating nodes.
3. The shared Mellin/heat zeta infrastructure on main remains untouched.

## Formalization and verification status

RequestProject/Jorgenson/ForwardThetaSchur.lean: SIX new sorry-free
source-level proofs (full arbitrary-matrix finite Schur completion,
normal lower bound, Gaussian bound, centered square, finite centered
square sum, finite Gaussian envelope). These are UNCOMPILED, not
kernel-verified; Lean/Mathlib is absent from this runtime.

An independent SymPy/NumPy audit (local companion script) passed one
symbolic full-matrix Schur identity; 180 randomized SPD block identities;
180 centered shifted lattice finite sums; 180 complex normal-mode
Fourier-Jacobi bounds; and 180 transverse theta-variation checks for
g=1,2,3. A genus-two model with c_* !=0 verifies the 1/T correction.

## The exact remaining forward gate

Formalize nearest-integer reindexing, the infinite Z^g geometric
majorant and actual complex theta series in Lean, then FJ and Q.
Attach the geometric plumbing-period family and theta-characteristic
nonvanishing/vanishing order. Only then may the reverse agent consume
a kernel-certified J2.4 producer. The reverse agent continues its
signed spectral/Quillen obligations independently.
