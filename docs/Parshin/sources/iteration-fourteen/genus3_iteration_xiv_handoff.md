# Genus-three iteration XIV — explicit bielliptic normalization, Hodge leading coefficient, and a hidden bad prime

**Date:** 2026-10-08. **Repository:** [`ChangweiZhou/arithmetic-cohomology`](https://github.com/ChangweiZhou/arithmetic-cohomology), active [`codex/parshin-ramification`](https://github.com/ChangweiZhou/arithmetic-cohomology/tree/codex/parshin-ramification), most recently inspected commit `b6344c84f98303fd9c762d52f7e0135b3f4cc44e`.

**Statement discipline:** Every polynomial and modular computation below is checked by `genus3_iteration_xiv_verify.py`, with an exact JSON receipt. Classical genus-two covering, plumbing, and published Faltings-delta theorems are used as external mathematical theorems; none of this iteration has yet been Lean-kernel checked. No GitHub writes were made.

## 1. Fixed geometric object

Consider the same genus-three plane-quartic family from iteration XIII:

\[
F_t(X,Y,Z)=X^4+Y^4+Z^4-XYZ(X+Y+Z)+tX^2Y^2.
\]

At `t=0`, it has exactly one ordinary node at `[1:1:1]` over `Qbar`, a nonseparating node. The node's Hessian in affine coordinates `x=X/Z`, `y=Y/Z` is

\[
H=\begin{pmatrix}10&-5\\-5&10\end{pmatrix},\quad \det H=75,
\quad \partial F_t/\partial t\big|_{(1,1,0)}=1.
\]

The smoothing is transverse. Its central normalization therefore has genus `3-1=2`.

## 2. Actual normalization and smooth sextic

Project from the node via `x=1+u`, `y=1+wu`. Direct polynomial expansion is

\[
F_0(1+u,1+wu,1)=u^2 Q(u,w),\qquad Q=A(w)u^2+B(w)u+C(w),
\]

where

\[
A=w^4+1,\quad B=4w^3-w^2-w+4,\quad C=5(w^2-w+1).
\]

In the function field put `h=2Au+B`. Then

\[
h^2=D(w)=B^2-4AC=-4w^6+12w^5-27w^4+34w^3-27w^2+12w-4.
\]

Its polynomial discriminant is exactly

\[
\operatorname{Disc}_w(D)=-8957952000=-2^{15}3^7 5^3\ne0.
\]

This confirms smooth genus 2 in characteristic 0, with potential good reduction of the normalization at all primes `p>=7` in this hyperelliptic model.

Under `v=2w-1`, `Y=4h`, we have

\[
\boxed{N:\quad Y^2=-(v^6+12v^4+21v^2+30).}
\]

The displayed `N` is the smooth projective normalization of `F_0=0`: the original quartic is irreducible and the function field is identified birationally with the smooth hyperelliptic curve.

## 3. Two elliptic quotients, including their holomorphic differentials

The even sextic gives two involutions:

- `sigma:(v,Y) -> (-v,Y)`;
- `sigma':(v,Y) -> (-v,-Y)`.

They yield degree-two quotient maps to smooth genus-one curves

\[
\begin{aligned}
E_+ &: Y^2=-Q(z),\\
E_- &: U^2=-zQ(z),\\
Q(z)&=z^3+12z^2+21z+30,
\end{aligned}\qquad z=v^2,\quad U=vY.
\]

Both have explicit rational points at infinity or `(z,U)=(0,0)`. The exact `j` values are

\[
 j(E_+)=-\frac{19683}{10},\qquad j(E_-)=\frac{1073733}{1000}.
\]

The classical bielliptic genus-two theorem gives a `(2,2)`-isogeny between `Jac(N)` and `E_+ x E_-`; the polarization/kernel comparison is not supplied as a Lean result. **The Hodge determinant calculation below does not require an isogeny theorem**, because the two degree-two maps suffice directly.

## 4. Exact limiting dualizing differentials

For `t != 0`, use the plane-adjunction basis

\[
\omega_0=\frac{dx}{F_{t,y}},\qquad
\omega_1=\frac{(x-1)dx}{F_{t,y}},\qquad
\omega_2=\frac{(y-1)dx}{F_{t,y}}.
\]

It is a unimodular change of the original canonical residue basis `(1,x,y)dx/F_{t,y}`. On the central normalization, the identity `F_{0,y}=u Q_w` and the equation `Q=0` give

\[
\frac{dx}{F_{0,y}}=\frac{du}{uQ_w}=-\frac{dw}{u(2Au+B)}=-\frac{dw}{uh}.
\]

Therefore the two regular differentials of the normalized genus-two curve are

\[
\omega_1\big|_N=-\frac{dw}{h}=-2\frac{dv}{Y},\qquad
\omega_2\big|_N=-\frac{w\,dw}{h}=-(v+1)\frac{dv}{Y}.
\]

The two preimages of the node on `N` have `u=0`, so `C(w)=0`. Since `gcd(B,C)=1`, their residues for `omega0` are

\[
 \operatorname{Res}_{p_\pm}(\omega_0)=\frac{1}{C'(w_\pm)}
 =\pm\frac1{5i\sqrt3},\qquad
 \big|\operatorname{Res}\big|^2=\frac1{75}.
\]

Here the overall sign depends on which branch is named `+` and the orientation of the residue coordinate.

## 5. Diagonalized genus-two Hodge block

Use the standard norm `N_E(eta)=i/2 * int_E eta wedge conjugate(eta)`. Define

\[
N_+=\left\|\frac{dz}{Y}\right\|^2_{E_+},\qquad
N_-=\left\|\frac{dz}{U}\right\|^2_{E_-}.
\]

Let `eta0=dv/Y`, `eta1=v dv/Y` on `N`. These satisfy

\[
\pi_-^*(dz/U)=2\eta_0,\qquad \pi_+^*(dz/Y)=2\eta_1.
\]

Because both quotient maps have degree 2,

\[
\|\eta_0\|_N^2=\frac12N_-,\qquad
\|\eta_1\|_N^2=\frac12N_+.
\]

They are **orthogonal**: under `sigma:(v,Y)->(-v,Y)`, the first is anti-invariant and the second invariant; `sigma` preserves the Hodge pairing. Moreover, the change of basis from `(eta0,eta1)` to `(omega1,omega2)=(-2eta0,-eta0-eta1)` has determinant 2. Thus the exact limiting genus-two Gram determinant is

\[
\boxed{\det G_N(\omega_1,\omega_2)=N_+N_-.}
\]

This eliminates an abstract two-by-two genus-two period determinant in favor of two elliptic Hodge norms. It is a classical geometric argument supported by the exact algebraic identities; global analytic isometry maps are not yet in Lean.

## 6. Explicit leading compact Hodge determinant

Set `L=-log|t| -> +infinity` through the complex punctured disk. The ordinary transverse node has a plumbing annulus `ab=t*(nonzero unit)`.

Near that annulus, `omega0=r da/a + regular`, with `|r|^2=1/75`, whereas `omega1,omega2` have zero limiting residues and converge to the holomorphic forms in section 5. With the standard norm `i/2 int omega wedge conjugate(omega)`, direct annular integration gives

\[
 \|\omega_0\|_{C_t}^2=\frac{2\pi}{75}\,L+O(1).
\]

The cross terms with the zero-residue forms stay bounded, and the remaining `2x2` Gram block converges to the one on `N`. Classical plumbing/Fay period convergence then yields

\[
\boxed{\det G(C_t;\omega_0,\omega_1,\omega_2)=
 \frac{2\pi}{75}\,N_+N_-\,L+O(1).}
\]

The coefficient is unchanged by rescaling the plumbing parameter by a nonzero analytic unit. This is **strictly stronger information** than merely establishing `det G > c L` with unspecified `c>0`.

The local archimedean Hodge-degree contribution of the indicated plane frame is therefore

\[
 -\log\|\omega_0\wedge\omega_1\wedge\omega_2\|_{\mathrm{Hdg}}
 =-\frac12\log L-\frac12\log\!\left(\frac{2\pi}{75}N_+N_-\right)+o(1).
\]

**Do not treat this local archimedean expression as the stable Faltings height of an arithmetic specialization:** the latter also depends on the integral Hodge lattice at all finite primes.

## 7. Faltings delta: published one-node theorem, exact genus-three coefficient

The degeneration is irreducible and nonseparating: its polarized dual graph is a loop of edge length 1 at a genus-two vertex. The standard Jorgenson-Wentworth one-node asymptotic, generalized by Robin de Jong, states

\[
 \delta_F(C_t)= -\frac{4g-1}{3g}\log|t| -6\log(-\log|t|)+O(1).
\]

At `g=3`, with `L=-log|t|`:

\[
\boxed{\delta_F(C_t)=\frac{11}{9}L-6\log L+O(1).}
\]

Equivalently the graph has `delta_graph=1`, `epsilon_graph=2/9`. The log-log coefficient `-6` is required and cannot be ignored.

References: R. de Jong, *Faltings delta-invariant and semistable degeneration*, JDG 111 (2019), arXiv:1511.06567; Jorgenson-Wentworth single-node asymptotics as recalled in de Jong's thesis §2.4.

Combining sections 6–7 shows the exact cancellation

\[
\boxed{12\left[-\frac12\log\det G(C_t)\right]-\delta_F(C_t)
 =-\frac{11}{9}L+O(1).}
\]

This is an identity of the **archimedean asymptotic pieces in a fixed frame**, not an arithmetic BMY theorem. The cancellation itself is consistent with the Mumford/Noether metric relation.

## 8. Newly discovered arithmetic obstruction: t=7 has a second bad prime

A tempting but incorrect inference in prior iterations was: choosing `t=p^n` and controlling the node above `p` essentially controls the stable discriminant. The example `t=7` disproves this shortcut.

Over `F_61`, the actual affine Jacobian ideal of `F_7` has reduced lexicographic Gröbner basis

\[
\begin{cases}
 y-27x^2+20x-11=0,\\
 x^3-22x^2+7x-29=(x-10)(x-30)(x+18)=0.
\end{cases}
\]

Hence **there are exactly three geometric affine singular points**:

\[
(10,10),\quad(30,43),\quad(43,30).
\]

No singularities occur on the line at infinity because `t^2 != 4 mod 61`; the projective partial derivative equations would force that identity if a singular point existed at infinity.

All three affine Hessian determinants are nonzero:

\[
 \det H\equiv 6,16,16\pmod{61}.
\]

Moreover, evaluating the integral polynomial at those residue lifts and dividing by 61 yields respectively

\[
 F_7(x_i,y_i)/61\equiv38,21,21\pmod{61}.
\]

The nondegenerate Hessian gives a unique 61-adic critical lift of each point. Because the gradients at the residue lift are divisible by 61, moving to the lifted critical point changes the critical value only modulo `61^2`. Thus all three smoothing parameters have 61-adic order precisely one. These three ordinary nodes each have **thickness one**. The model has local stable boundary contribution

\[
\boxed{D_{61}=3\log 61.}
\]

At `p=7`, reduction is `F_0` and the same transverse node has thickness one, so `D_7=log 7`. The global discriminant consequently has at least these two finite-place contributions (plus any further bad primes). This is **not** a counterexample to BMY; it is a concrete counterexample to the inference that the factorization of `t` describes all bad places.

Note also that `t=p^n` tends to infinity at the real embedding, whereas our analytic formula concerns `t->0` in the complex disc. Substituting `t=p^n` into `L=-log|t|` is invalid. Substituting `t=1/p^n` makes it archimedean-small, but introduces denominators, requiring an integral-model and frame change at finite primes. This is a second independent arithmetic obstruction to naive mixing of the two local asymptotics.

## 9. Next focused theorem, without scope creep

**Complete the actual relative dualizing/Hodge comparison for the one-node semistable disc**, and prove that the two standard elliptic quotient norm maps supply the limiting regular Gram block. This needs no six-dimensional Monte Carlo exploration and no full Quillen spectral determinant: de Jong's published theorem supplies the Faltings delta coefficient for this one-node shape.

Concrete Lean targets:

1. `NodalNormalization`: formalize the exact `F0 = u^2 Q`, `h^2 = D`, `Y^2 = -(...even sextic...)`, squarefreeness, and birational normalization map.
2. `NodalEllipticQuotients`: define the two degree-two maps, their pullback differential identities, and involution eigenspaces.
3. `NodalHodgeBlock`: derive orthogonality and determinant `N_+ N_-` from those maps, with exact Hodge norm change under a degree-two holomorphic cover.
4. `NodalPlumbing`: instantiate a standard plumbing/period theorem and prove the leading coefficient `2*pi/75` from the actual residue and a local annulus.
5. `NodalDelta`: import the one-node Jorgenson-Wentworth/de Jong asymptotic as an *explicitly cited classical theorem interface*, not a Lean theorem produced by polynomial algebra.
6. `ArithmeticSpecializationAudit`: formalize a direct finite-field certificate for the three additional nodes at `61` when `t=7`; keep exact stable lattice/height interpretations separate.

**Do not claim any unconditional global arithmetic BMY conclusion from this local asymptotic.** The remaining number-field task is uniform comparison of the arithmetic model's integral Hodge determinant and *all* stable finite-place contributions along an explicitly chosen infinite arithmetic sequence. The one-node coefficient `11/9` is known and does not by itself decide the sign of `W-3D` globally.

## 10. Verification

Run:

```bash
python genus3_iteration_xiv_verify.py
```

The script checks: node blow-up polynomial identity; exact sextic discriminant; two elliptic quotient polynomial equations and `j`-values; canonical differential identities; node residues and local Hessian; the complete mod-61 singular scheme and its three Hessians/critical values; Gram-block determinant coefficient algebra. It prints separate labels for external analytic inputs; it does **not** claim those are SymPy or Lean proofs.

## GitHub update during the iteration

The branch subsequently advanced to `b6344c84` (2026-10-08 23:08 UTC), importing licensed Fredholm-alternative and Gårding solvability proofs from `EllipticPDE`. These are verified **abstract** Hilbert-space components and are not yet an actual compact-curve Dolbeault/Hodge or Quillen realization. They do not change the explicit normalization, node residues, elliptic Hodge block, or the extra prime-61 countercheck in this handoff. See `docs/IMPORTED_FREDHOLM_GARDING_2026-10-08.md` in the branch.
