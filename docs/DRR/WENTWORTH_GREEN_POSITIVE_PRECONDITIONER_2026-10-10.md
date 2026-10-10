# Wentworth: Green-positive Fourier preconditioning, without a small-Q assumption

Date: 2026-10-10. Source basis: Wentworth, *Precise Constants in
Bosonization Formulas on Riemann Surfaces. I* (2008), Lemma 3.3 and
Proposition 3.5; and *Addendum to Gluing Formulas for Determinants of
Dolbeault Laplacians on Riemann Surfaces*, Sections 2–4.

## Actual problem, after reconciliation with moving main

The accepted files WentworthHarmonicFiniteEnergy, WentworthHarmonicFiniteGalerkin,
WentworthHarmonicGalerkinInverse, WentworthHarmonicQScalar,
WentworthHarmonicQDiagonal, WentworthHarmonicQProducer,
WentworthHarmonicQGraph and WentworthHarmonicQShortTime establish
literal radial ODE harmonic continuations and inverses only in bounded-Q
smallness regimes. The main analytic bottleneck is not the constant
algebra, already checked, but the actual exterior geometric normal map
and its global zero-mean harmonic extension inverse.

This iteration keeps the existing results and attacks the smallness
restriction using *Wentworth's Green positivity*, with a proof independent
of the operator norm of Q.

## Finite theorem implemented in Lean

For a finite Fourier index set I, choose positive frequencies omega_i
and a linear map Q. Assume only that

    sum_i y_i (omega_i y_i + (Q y)_i) >= 0        (Green)

for every y, and choose diagonal multipliers s_i such that

    omega_i s_i^2 <= 1/2.

Let S=diag(s_i), U=I+SQS, and A=I+S^2 Q.

Then the **constructed** U satisfies

    <x,Ux>
      = ||x||² + <Sx,Q Sx>
      >= ||x||² - sum_i omega_i (s_i x_i)^2
      >= 1/2 ||x||².

Thus U is injective and, on the finite-dimensional space, invertible.
Crucially, no assumption about norm(Q), diagonal Q, or commutation was
used. To transfer injectivity from U=I+YX to A=I+XY, take
X=S and Y=SQ: if (I+XY)v=0, then (I+YX)Yv=Y(I+XY)v=0,
so Yv=0 and then v=0. Finite-dimensional rank-nullity gives an
actual linear inverse for A.

The scalar coefficient is not postulated. For n>=1 and inward time t>=0,

    k_t(n) = [1-exp(-2nt)]/(2n),
    s_n = sqrt(k_t(n)),
    n*s_n² = [1-exp(-2nt)]/2 <= 1/2.

The Lean endpoint finiteHarmonicGreenEquiv thereby proves
**for every t>=0**, including arbitrarily long collars, invertibility of
I+diag(k_t)Q on every finite positive-mode Galerkin space, provided the
supplied initial positive Green quadratic form holds.
This *does not* assume norm(Q)<2 or t*norm(Q)<1.

### Concrete source and audit

- RequestProject/Archimedean/WentworthGreenPreconditioner.lean
- RequestProject/Archimedean/WentworthGreenPreconditionerAudit.lean
- .github/workflows/wentworth-green-preconditioner.yml

The CI audit must pass before calling these statements kernel-checked.

## Infinite-dimensional theorem to formalize next (mathematical proof)

Let H=ell²({1,2,...};R), let N be the positive diagonal operator
(Nu)_n=n u_n, and let Q:H -> H be bounded. Suppose the **genuine
Green form assumption** holds on the form domain of N:

    sum_n n |u_n|² + <u,Qu> >= 0
    for all u with sum_n n |u_n|² < infinity.

Put S_t=diag(sqrt(k_t(n))) and B_t=diag(exp(-nt)).
Then S_t is bounded with norm(S_t)²<=1/2, and
N^(1/2) S_t is bounded with norm²<=1/2. Thus S_t H
lies in the form domain of N and

    <x,(I+S_t Q S_t)x>
      = ||x||² + <S_t x,Q S_t x>
      >= ||x||² - ||N^(1/2) S_t x||²
      >= 1/2 ||x||².

The bounded real bilinear form
b_t(x,y)=< (I+S_t Q S_t)x, y > is coercive.
By the Hilbert-space Lax-Milgram theorem, U_t=I+S_t Q S_t
has a bounded everywhere-defined inverse with ||U_t^-1||<=2.
(This does not require Q to be self-adjoint: coercive real
bilinear forms suffice.)

Now use the purely algebraic Jacobson/Woodbury identity

    (I+S_t² Q)^-1
        = I - S_t (I+S_t Q S_t)^-1 S_t Q.

Hence A_t=I+diag(k_t)Q is invertible *for every t>=0* and

    ||A_t^-1|| <= 1 + 2||S_t||²||Q|| <= 1 + ||Q||.

The literal radial ODE trace from WentworthHarmonicQProducer is
E_t = D_t A_t with D_t=diag(exp(nt)) on its graph domain.
The contraction B_t=diag(exp(-nt)) is the two-sided inverse of D_t
between H and this graph domain. Therefore

    E_t^-1 = A_t^-1 B_t

is bounded and everywhere-defined, without any smallness condition
on Q. The uniform bound is <=1+||Q||.

With separately justified integration of the radial Green flux and
the correct trace regularity, Wentworth's argument can sharpen this
last bound to ||E_t^-1||<=1. Do NOT infer the sharper result solely
from Lax-Milgram.

**Status:** The infinite proof in this section is a mathematical
handoff, NOT yet a kernel-checked Lean theorem. Formalizing S_t as a
bounded map on Mathlib lp², the weighted form-domain estimate, the
coercive continuous bilinear form, Lax-Milgram and the Woodbury
identity are distinct outstanding tasks. Mathlib provides
IsCoercive.continuousLinearEquivOfBilin, but no proof using that API
is claimed here.

## Geometric boundary remains genuinely open

A real punctured Riemann surface must supply P_R(1), prove the
Green-form positivity with correctly oriented outward normals,
identify mean-zero boundary Fourier traces, and verify that
Q=P_R(1)-|D| extends to a bounded operator on the chosen L² Hilbert
space (or adjust the form-domain framework if it does not).
Nothing above constructs this map or assumes its analytic properties
without evidence.

Once this geometric bridge is available, the accepted scalar
trace-class estimates for the universal annular and transfer symbols,
together with the geometric inverse bound, become candidates for
the full operator trace-class asymptotics of Proposition 3.5.
BFK determinant gluing, Dolbeault insertion and zeta/Quillen geometry
still require further independent work.

Avoid the invalid inference that the finite theorem, abstract infinite
harmonic model or source's final constants already prove a geometric
Riemann-surface determinant theorem. Equally avoid treating the
source's printed Proposition 3.3 extra pi as valid; its own Remark 3.4
and the already checked code give the pi-free identity.


## Checked acceptance receipt

**Passed:** [GitHub Actions #38087056751](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38087056751) compiled the final executable Lean theorem sources at commit
[`28d26d5d343d3567a6bd2dff974ce29cdddb1504`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/28d26d5d343d3567a6bd2dff974ce29cdddb1504).
Pinned Lean 4.28.0 with locked Mathlib completed **3,120** Lake jobs including the dedicated `WentworthGreenPreconditionerAudit` module. The nine kernel `#print axioms` reports give exclusively `propext`, `Classical.choice` and `Quot.sound`; no nonstandard axioms or `sorryAx` were found. The preceding failed run was solely a redundant `ring` after a tactic had closed its goal; it was removed before the successful build. Some harmless unused-section-variable linter messages remain. This was a **focused** import-closure build, not a full-repository or geometric Riemann-surface proof.
