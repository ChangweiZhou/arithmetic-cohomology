# Jorgenson forward: actual infinite theta-series parity transport

Forward base: 6d78b9193371f90dd6af151c54d71dd5d048a812.
Reverse Jorgenson branch was checked and remains at bfffb76655dad92daef8c6facff1809e00f7b209. The branches have NOT met.

For Im B,Im D >0 the genus-two period block
  Omega=[[B,-B/2],[-B/2,(B+D)/4]]
has imaginary determinant Im B * Im D / 4. Its true, absolutely
convergent genus-two theta series factors EXACTLY:

  Theta2(0,Omega) = theta3(B)*theta3(D) + theta2(B)*theta2(D),

theta3(Z)=sum_(n in Z) exp(pi i Z n^2),
theta2(Z)=sum_(n in Z) exp(pi i Z (n+1/2)^2)
         =exp(pi i Z/4)*jacobiTheta2(Z/2,Z).

The integer parity equivalence reindexes (m,n) through:
 even: (m,n)=(l+k,2k); odd: (m,n)=(l+k+1,2k+1).
Exponent identities become B*l^2+D*k^2 and
B*(l+1/2)^2+D*(k+1/2)^2.
Absolute one-variable summability follows from pinned Mathlib
summable_jacobiTheta₂_term_iff. Product summability uses
summable_mul_of_summable_norm, the disjoint sector sum uses
Summable.tsum_sum, and reindexing uses Equiv.tsum_eq. Fubini
uses tsum_mul_tsum_of_summable_norm.

New ForwardHumbertThetaFactorization.lean supplies nine source-level
theorem drafts: two genuine one-variable summability theorems, two
double-product convergence theorems, sector convergence, the infinite
tsum factorization, two exact Jacobi-function identifications, and
the final Jacobi expression. No new axioms or sorry proof holes were
introduced. The file has NOT been elaborated by Lean: this environment
has no Lean/Lake toolchain and no Actions minutes were used. API names
and import paths were checked against Mathlib pinned revision
8f9d9cff6bd728b17a24e163c9402775d9e6a365.

Independent tests passed 795 checks: 3 symbolic SymPy identities,
600 signed-integer bijection cases, 64 full complex theta sum cases,
64 shifted theta2 cases, and 64 normalized log-metric cases, all
with mpmath precision 46 decimals. Tests do not certify Lean code.

The exact mathematical factorization holds for adapted period blocks,
NOT automatically in the symplectic basis of the hyperelliptic
curve C_t. Prove the integral homology action and polarised isogeny
that give this Humbert form (and characteristic transport). The exact
A-period relation alpha=-2beta is necessary but not sufficient.
Then compile the forward chain and obtain a concrete reverse Theorem 2.4
declaration. The source's original all-node Theorem 2.4 must be
restricted/corrected for separating-node cases.
