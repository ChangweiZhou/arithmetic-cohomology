# Jorgenson forward iteration 16: exact bielliptic geometry and the true Tate interface

## Status of the two branches

On this inspection, `jorgenson/forward-deligne-20261011` was at
`66aa137a16b2a48d16c123fa7d307580588306da`, while
`jorgenson/reverse-deligne-20261011` was still at its starting SHA
`bfffb76655dad92daef8c6facff1809e00f7b209`. The reverse branch
has published **no separate Jorgenson reverse theorems**. Therefore no
forward/reverse theorem has been glued or Lean compiled. `main` is
moving independently and must not be conflated with the reverse branch.

## 1. Two explicit elliptic quotients of the same genus-two smoothing

Let

  C_t: y²=(x²-t)(1-x²)(4-x²),   0<t<1/16.

Its commuting non-hyperelliptic involutions `(x,y)↦(-x,y)` and
`(x,y)↦(-x,-y)` have invariant coordinates:

  u=x², Y=y:    E_t^+: Y²=(u-t)(1-u)(4-u);
  u=x², W=xy:   E_t^-: W²=u(u-t)(1-u)(4-u).

These identities, involution invariance and the pullback of differentials
are algebraic; see `ForwardBiellipticQuotients.lean`. In particular,

  pullback(du/Y) = 2x dx/y,
  pullback(du/W) = 2 dx/y,

on the common smooth locus. Thus the **two globally defined differentials**
from the previous iteration arise from different elliptic quotients.
No abstract global collar-matching assumption is involved here.

Both quotient curves are elliptic for `t≠0,1,4`. At the node,

  E_0^+: Y²=u(1-u)(4-u) is a smooth elliptic cubic,
  E_0^-: W²=u²(1-u)(4-u) has a node at u=W=0.

The exact root discriminants are

  Δ_+=9(t-1)²(t-4)²,
  Δ_-=144 t²(t-1)²(t-4)².

This locates the nonseparating degeneration in precisely one quotient.

## 2. Explicit modular invariants and cusp order

Choose Legendre cross ratios

  lambda_+=(1-t)/(4-t),
  lambda_-=3t/(4-t).

Using `j(lambda)=256(1-lambda+lambda²)^3/[lambda²(1-lambda)²]`,
we obtain the exact rational formulas

  j(E_t^+)=256(t²-5t+13)^3/[9(t-4)²(t-1)²],
  j(E_t^-)=16(13t²-20t+16)^3/[9t²(t-4)²(t-1)²].

So

  j(E_0^+)=35152/9,
  lim(t→0) t²*j(E_t^-)=4096/9.

Via the standard modular `j(q)=q^-1+744+O(q)` expansion, the
**elliptic** modular nome is

  q_-(t)=(9/4096)t²+O(t³),
  tau_-(t)=(log q_-(t))/(2πi)
           =(log t)/(πi)+(log(9/4096))/(2πi)+O(t).

This explains the factor of 2 between the degenerating elliptic quotient
period and the leading period of the genus-two smoothing, namely

  Ω_22(t)=(log t)/(2πi)+c_0+O(t).

**Do not identify `tau_-(t)` with `2Ω_22(t)` exactly.** The global
A-normalization subtracts an elliptic holomorphic differential and the
polarized isogeny changes the constant and characteristic. Numerical
comparison at t=10^-5 gave `Ω_22−tau_-/2≈−0.390849636 i`; the difference
converges to a nonzero constant, not zero. A naive product-theta
factorization would therefore be incorrect.

## 3. Positive-genus normalization and an actual 2-isogeny

The original central nodal genus-two curve has elliptic normalization

  E: v²=(1-x²)(4-x²).

The nonconstant map

  (x,v) ↦ (u=x²,Y=xv)

lands on `E_0^+`, has generic degree two, and is unramified between
smooth genus-one curves. These facts establish an elliptic 2-isogeny
after selecting origins. The elliptic normalization is NOT the surviving
quotient itself. Their j-values are

  j(E)=1556068/81,     j(E_0^+)=35152/9.

They satisfy the classical degree-two modular polynomial

  Phi_2(j(E),j(E_0^+))=0,

where

  Phi_2(X,Y)=X³+Y³−X²Y²+1488XY(X+Y)
             −162000(X²+Y²)+40773375XY
             +8748000000(X+Y)−157464000000000.

This exact large rational identity is included as a tiny Lean
`norm_num` proof. Its relevance is that Theorem 2.4 uses the **period
matrix of the actual normalization E**, not of the 2-isogenous quotient.
The quotient geometry must be transported through the polarization
before using the existing theta estimates.

## 4. Precise status of the forward/reverse meeting

The reverse branch is still the unchanged base, so there is **no actual
meeting**. The first legitimate interface must be a theorem about the
same normalized spin/theta datum and the same homology basis.

For one nonseparating node with a nonvanishing limiting theta constant,
the forward target is

  -log ||theta||²(0,Ω_t)
     = (1/2)log(4π/T) -log||theta||²(0,Ω_E)+o(1),
  T=-log|t|².

For a separating node the log-log term is absent. The printed
all-node statement of Theorem 2.4 and the O(|t|) inverse-polarization
error in Proposition 2.2 were previously shown to be incorrect as
stated; the corrected interfaces are necessary for honest gluing.

The newest source lemmas certify **only polynomial/invariant arithmetic
at the source level**. Lean kernel verification is unavailable in the
current container, and genus/smooth compactification/isogeny and the
modular q-expansion have not been formalized as geometric theorems.
No Actions or reverse-branch writes occurred.

## 5. Next non-circular task

Prove the integral-homology lattice comparison for
`Jac(C_t) -> E_t^+ × E_t^-`, including its `(2,2)` polarization kernel.
Derive the characteristic-level identity relating genus-two theta to
the two quotient theta functions, with the actual normalization E at
`t=0`. Then connect that identity to the already formalized one-variable
Mathlib Jacobi theta decay, and compile all source-level Lean proofs.
This is the missing bridge to a *verified* corrected Theorem 2.4 for
the explicit genus-two family, not a conditional theorem restating
Fay's expansion.
