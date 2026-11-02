# Jorgenson forward: symplectic involution eliminates the half-period obstruction

**Date:** 2026-10-11 local (2026-10-12 UTC). **Repository:** `ChangweiZhou/arithmetic-cohomology`, branch `jorgenson/forward-deligne-20261011`. **Starting head:** `6f1809b8a576a9bc8cc0c7f10d17057b520985c0`.

## Live branch meeting status: NO

The named reverse branch `jorgenson/reverse-deligne-20261011` remains at `bfffb76655dad92daef8c6facff1809e00f7b209` and contains no reverse Theorem 2.4 declaration. This forward milestone does not claim a meeting or a Lean-certified full Theorem 2.4. It avoids Github Actions.

## Geometric input: the actual genus-two involution

For the genuine compact genus-two hyperelliptic smoothing

\[
 C_t:\quad y^2=(x^2-t)(1-x^2)(4-x^2),\quad 0<t<1/16,
\]

let \(\sigma(x,y)=(-x,y)\). The global holomorphic differentials \(\omega_0=dx/y\) and \(\omega_1=x\,dx/y\) obey \(\sigma^*\omega_0=-\omega_0\) and \(\sigma^*\omega_1=\omega_1\). The previous exact A-period symmetry \(\alpha(t)=-2\beta(t)\), with \(\gamma(t)\) the remaining period, makes the A-normalized vanishing form (in the preceding orientation)

\[
\eta_{v}=\frac{\omega_0}{\alpha}+\frac{\omega_1}{2\gamma},\qquad
\eta_e=\frac{\omega_1}{\gamma}.
\]

Reverse the orientation of \(A_v\) and its dual \(B_v\), and set \(\widetilde\eta_v=-\eta_v\). Then

\[
\sigma^*\widetilde\eta_v=-\widetilde\eta_v-\eta_e,
\qquad \sigma^*\eta_e=\eta_e.
\]

The oval cycles around the three real branch cuts have one integral homology relation (the boundary of a lifted cut-domain). With the compatible reversed orientation, the induced A-lattice action is

\[
\sigma_* A_v=-A_v,\qquad \sigma_*A_e=A_e-A_v.
\]

**Important formalization boundary:** the equation for this cycle action, and the standard compact-surface intersection pairing, are justified geometrically but are NOT yet encoded as cycles in Lean. The new Lean file proves the resulting complex and integral linear algebra only.

## Exact mixed-period constraint, without choosing an even shear

Write the normalized period matrix, ordered \((v,e)\), as

\[
 \Omega=\begin{pmatrix}w&c\\c&B\end{pmatrix},\qquad
 \Omega_{ij}=\int_{B_j}\eta_i.
\]

By preservation of the symplectic intersection form, the above A-action forces

\[
\sigma_*B_e=B_e+pA_v+qA_e\qquad (p,q\in\mathbb Z).
\]

Indeed if \(\sigma_*B_e\) has B-coefficients \(r,s\), the intersections with \(\sigma A_v=-A_v\) and \(\sigma A_e=A_e-A_v\) force \(-r=0\) and \(s-r=1\), hence \((r,s)=(0,1)\). Applying the A-normalized form \(\widetilde\eta_v\) to the same B-period in two ways yields

\[
-c-B=\int_{B_e}\sigma^*\widetilde\eta_v
=\int_{\sigma B_e}\widetilde\eta_v=c+p.
\]

Therefore

\[
\boxed{2c+B=-p\in\mathbb Z.}
\]

Set \(r=-p\). Then \(c=-B/2+r/2\), with *unknown integer parity*. This removes the overly strong assumption \(c=-B/2\) from prior forward work. The integer offset is purely real, so the positive imaginary polarization determinant remains exactly

\[
\det\operatorname{Im}\Omega=\frac{(\Im B)(\Im D)}4,
\qquad D=4w-B.
\]

The matrix identity behind the symplectic argument is

\[
M\Omega-\Omega M^T=
\begin{pmatrix}0&-(B+2c)\\B+2c&0\end{pmatrix},
\qquad M=\begin{pmatrix}-1&-1\\0&1\end{pmatrix}.
\]

## Stronger theta theorem: parity of integral shear does not affect the leading term

For any integer \(r\), let \(c=-B/2+r/2\), \(w=(B+D)/4\), and \(a=\Im B>0,\ y=\Im D>0\). The theta exponent is

\[
Q_r(m,n)=B(m-n/2)^2+D(n/2)^2+r mn.
\]

Partition \(n\in\mathbb Z\) by parity, with the exact bijection from the previous forward module:

- \(n=2j,m=\ell+j\): the integer shear contributes \(\exp(\pi i\,2rmj)=1\), yielding \(\theta_3(B)\theta_3(D)\).
- \(n=2j+1,m=\ell+j+1\): if \(r\) is even the shear phase is 1 and this sector is \(\theta_2(B)\theta_2(D)\). If \(r\) is odd, reflection \(\ell\mapsto-\ell-1\) preserves both half-integer Gaussian squares but changes the phase by \((-1)^{r(-2\ell-1)(2j+1)}=-1\). Every odd Fourier layer therefore cancels by a fixed-point-free involution.

The absolutely convergent infinite series satisfies the **parity-corrected exact identity**

\[
\boxed{
\Theta_2(0,\Omega)=
\begin{cases}
\theta_3(B)\theta_3(D)+\theta_2(B)\theta_2(D),&r\ \text{even},\\
\theta_3(B)\theta_3(D),&r\ \text{odd}.
\end{cases}}
\]

Thus for either parity, as \(y\to\infty\), the genus-two theta constant approaches \(\theta_3(B)\). The exact polarization determinant is independent of the shear parity.

For \(q=e^{-\pi y}\), define \(R=2q/(1-q)\) and \(S=2e^{-\pi y/4}/(1-q)\). If \(\theta_3(B)\neq0\), then

\[
\left|\frac{\Theta_2(0,\Omega)}{\theta_3(B)}-1\right|
\le R+\mathbf1_{2\mid r}\left|\frac{\theta_2(B)}{\theta_3(B)}\right|S=:\eta_r.
\]

Whenever \(\eta_r\le1/2\), the existing scalar logarithm secant inequality gives

\[
\left|-\log N_\Omega+\log N_B+\frac12\log(y/4)\right|\le4\eta_r,
\]

where \(N_\Omega=\sqrt{ay/4}|\Theta_2(0,\Omega)|^2\) and \(N_B=\sqrt a|\theta_3(B)|^2\).

For the explicit hyperelliptic degeneration, the previous mathematical period calculation gives \(w(t)=\log t/(2\pi i)+c_0+O(t)\), while \(B(t)\to B_0\in i\mathbb R_{>0}\); hence \(y(t)=T/\pi+O(1)\), \(T=-\log t^2\). The corrected single-nonseparating-node Jorgenson theta term follows mathematically **without determining the parity of the integral B-cycle shear**:

\[
-\log N_{\Omega_t}=
\frac12\log\frac{4\pi}{T}
-\log\left(\sqrt{\Im B_0}\,|\theta_3(B_0)|^2\right)+o(1).
\]

This is not the original unrestricted multi-node Theorem 2.4, whose separating-node formula is false, and it is not yet a Lean-kernel-certified theorem. The remaining source obligations are the compact homology A-cycle relation, period/cycle comparison, an absolutely summable outer-tSum transport for all integer shears, and compiler checks.

## New formalization and audit

- `ForwardBiellipticSymplecticInvolution.lean` formalizes the involution of normalized differential coefficients, the integral B-coefficients from intersection equations, the mixed-period commutator, and the integral-half-shear algebra.
- `ForwardHumbertShiftParity.lean` formalizes even/odd quadratic exponents, their exponential parity phase, the half-integer reflection, and infinite-tSum cancellation of each odd Fourier layer for odd shears. The completed full shifted genus-two Fubini/reindex theorem is mathematically documented above but remains a Lean implementation task.
- Pinned Mathlib references checked: `Complex.exp_int_mul`, `Complex.exp_pi_mul_I`, `Complex.exp_two_pi_mul_I`, `Int.odd_mul`, `neg_one_zpow_eq_ite`, and the reindexing lemmas used in the previous factorization.
- Independent SymPy/NumPy/mpmath audit passed **1,688** checks, including 250 full theta splitting cases, 12 high-precision full theta cases, and 120 logarithmic metric bounds.

Neither `lean` nor `lake` is installed locally. The new proofs are uncompiled source-level drafts with no sorry/axiom declarations. No GitHub Actions were run; reverse branch and main were not modified.
