# Forward iteration 17: exact Humbert (2,2)-theta splitting

Status checked October 11, 2026. Forward parent 209932ac9787ab98c9f0867ae9db3726df2bb919. The named reverse Jorgenson branch is still at bfffb76655dad92daef8c6facff1809e00f7b209, with no Jorgenson theorem interface: NO, the branches have not met.

## Exact mathematical producer

Let B,D in the complex upper half-plane and set
  Omega = [[B,-B/2],[-B/2,(B+D)/4]].
Then det(Im Omega)=(Im B)(Im D)/4, while the S-transform in the first elliptic direction gives [[-1/B,-1/2],[-1/2,D/4]], the discriminant-4 Humbert form. The latter is compatible with the known (2,2)-split period normal form. IMPORTANT: no proof that the particular hyperelliptic A/B cycles yield c=-B/2 is claimed here.

Write Q(m,n)=B*(m-n/2)^2+D*(n/2)^2. Partition the entire integer lattice, including negative indices, by
 even: n=2k,m=l+k; odd: n=2k+1,m=l+k+1.
Then Q_even=B*l^2+D*k^2 and
 Q_odd=B*(l+1/2)^2+D*(k+1/2)^2.
For Im B,Im D>0 the two-dimensional theta series is absolutely summable, so the bijection and Fubini give the exact identity
  Theta_2(0,Omega) = theta3(B)*theta3(D)+theta2(B)*theta2(D),
theta2(Z) = sum over integer n of exp(pi*i*Z*(n+1/2)^2).
The theta2 term equals exp(pi*i*Z/4)*jacobiTheta2(Z/2,Z) with pinned Mathlib.

## Quantitative metric consequence

For y=Im D and q=exp(-pi*y), set
 R=2q/(1-q); S=2exp(-pi*y/4)/(1-q).
Geometric majorants give |theta3(D)-1|<=R, |theta2(D)|<=S.
If theta3(B)!=0, let eta=R+abs(theta2(B)/theta3(B))*S.
If eta<=1/2, theta2D and theta3D tails ensure
  abs(-log N_Omega+log N_B+0.5*log(y/4))<=4eta,
where N_Omega=sqrt(Im B*Im D/4)*abs(Theta)^2 and
N_B=sqrt(Im B)*abs(theta3(B))^2.
If y=T/pi+O(1) with T=-log|t|^2, this gives the corrected
one-nonseparating-node Theorem 2.4 leading log-log term.

## Critical remaining geometric and Lean obligations

* Prove the integral homology basis/polarization comparison for the ACTUAL family, giving the half-integral Humbert form with the appropriate theta characteristic. The quotient isogeny alone does NOT establish c=-B/2 in the current basis.
* Complete Lean infinite tsum transport by parityLatticeEquiv and
  Summable.tsum_sum, tsum_mul_tsum_of_summable_norm, and the pinned
  hasSum_jacobiTheta₂_term. This commit formalizes the integer bijection
  and exact summand identities only.
* Compile these and earlier drafts with Lean; this runtime has neither Lean
  nor Lake and CI Actions budget should not be consumed.
* Obtain an actual reverse Theorem 2.4 declaration; the named reverse branch
  has published none. Separating nodes cannot carry the printed all-node log-log contribution.

Independent local mpmath/SymPy audit: 1,360 checks passed, including
the full infinite-series identity, determinant, and metric bound.
Numerical tests do NOT provide Lean kernel certification.
