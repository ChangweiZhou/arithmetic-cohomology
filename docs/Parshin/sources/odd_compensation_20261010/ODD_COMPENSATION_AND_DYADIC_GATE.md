# Double-conic Petri/thickness: odd-prime compensation and the exact dyadic gate

**Date:** 10 October 2026  
**Status:** new paper-level argument and executable exact checks; **not** a Lean verification or a proof of the global arithmetic BMY target.  
**Input:** the supplied `BINARY_QUARTIC_PETRI_GEOMETRY.md` and the accompanying Parshin discussion; cross-checked with the Parshin certificate at repository commit `c557f3c3607671341fc19ed2ed6c173e4d203b7a`.

## Executive result

The local boundary-only certificate remains false. But on the **rational double-conic pencil**, its odd-prime *global* replacement can be proved directly, with a coefficient eight times smaller than the allowed thickness coefficient:

> **Theorem A (actual odd stable-place computation and compensation).** Let
> \[
> C_a:\ (XZ-Y^2)^2=a^2(X^4+Z^4),\qquad a=u/v\in\mathbb Q^\times,
> \quad (u,v)=1,\quad uv\ne0,
> \]
> and set \(Q=4u^4-v^4\). After the at-most-quadratic extension
> \(K=\mathbb Q(\sqrt{v/u})\), all *odd* places have stable models, and the normalized odd-place primitive Petri and nonseparating thickness contributions are precisely
> \[
> H_{\rm odd}=\log|u|_{\rm odd},\qquad
> D_{0,\rm odd}=2\log|Q|_{\rm odd},\qquad
> D_{1,\rm odd}=0.
> \]
> Here \(|m|_{\rm odd}=|m|/2^{v_2(m)}\), and ``normalized'' means dividing arithmetic local degrees by the degree of the number field. The same formulas hold after further extensions giving stable reduction at 2.
>
> Moreover, for every such pair \((u,v)\),
> \[
> \boxed{H_{\rm odd}\le\frac14D_{0,\rm odd}.}\tag{A}
> \]
> The coefficient \(1/4\) is **asymptotically sharp** along a Pell sequence. This is a theorem **about the odd finite contributions of this pencil**, not about arbitrary genus-three curves or the entire arithmetic inequality.

Thus the prescribed coefficient \(2 D_0\) has an odd finite-place margin of at least \((7/4)D_{0,\rm odd}\). This is a real global compensation for arbitrarily large hyperelliptic contact at one good prime, obtained from boundary thickness at **other primes**. It does not by itself settle the archimedean, dyadic, or field terms.

## 1. Geometry: all odd places, not just the two original witnesses

We use the integral monic tower from the attached note. Over a DVR \(R\), for \(a\in R\), form
\[
 \mathcal C=\operatorname{Proj}
 R[X,Z,U,Y]/(U^2-X^4-Z^4,\ Y^2-XZ+aU),
 \quad \deg(X,Y,Z,U)=(1,1,1,2).
\]
The monic decomposition
\[
 R[X,Z,U,Y]/(\cdots)
 =R[X,Z]\oplus R[X,Z]Y\oplus R[X,Z]U\oplus R[X,Z]YU
\]
provides actual two-chart global sections and \(\omega_{\mathcal C/R}\simeq\mathcal O(1)\), as calculated in the input. Therefore the *integral* Petri map has
\[
 \operatorname{coker}(\operatorname{Sym}^2H^0\omega\to H^0\omega^2)
 \simeq R/(a).\tag{1}
\]
The assertion is independent of the degree-four binary form as long as this monic tower is used; no stable-model conclusion follows automatically.

Fix an **odd** rational prime \(p\). Four mutually exclusive cases exhaust it:

| Condition | Integral stable geometry at \(p\) | Primitive Petri \(H_p/\log p\) | \(D_{0,p}/\log p\) |
|---|---|---:|---:|
| \(p\mid u\) | Smooth hyperelliptic via the weighted model | \(v_p(u)\) | 0 |
| \(p\mid Q\) | Plane quartic with two nonseparating nodes, thickness \(v_p(Q)\) each | 0 | \(2v_p(Q)\) |
| \(p\mid v\) | Smooth plane quartic after adjoining \(\sqrt{v/u}\) | 0 | 0 |
| Otherwise | Smooth plane quartic | 0 | 0 |

All have \(D_{1,p}=0\). The table uses normalized local arithmetic degrees if an extension is necessary.

### 1.1 Primes dividing \(u\): actual smooth hyperelliptic reduction

Here \(v_p(a)=v_p(u)>0\) and \(p\nmid v\). On the special fibre the weighted equations are \(XZ=Y^2\) and \(U^2=X^4+Z^4\). On \(X=1\), elimination gives \(u_0^2=1+y^8\), whose derivative conditions cannot vanish simultaneously in any odd characteristic: if \(2u_0=0\) and \(8y^7=0\), then \(u_0=y=0\), contrary to the equation. The other chart handles infinity. It is thus smooth of genus three, with ample relative dualizing sheaf. This **is** the stable model. Equation (1) gives \(H_p=v_p(u)\log p\).

### 1.2 Primes dividing \(Q\): the two nodes and their genuine thickness

Because \((u,v)=1\), \(p\mid Q\) with \(p\) odd forces \(p\nmid uv\), so \(a\) is a unit. In the \(X=1\) chart the plane quartic is
\[
 F(y,z)=(z-y^2)^2-a^2(1+z^4)=0.
\]
At an odd prime, the singularity equations force \(y=0\) and
\[
 z_0^2=(2a^2)^{-1}.
\]
Indeed \(F_y=-4y(z-y^2)\), and the alternative \(z=y^2\) is inconsistent with \(F_z=F=0\). The two points \((0,\pm z_0)\) are distinct after a finite etale residue extension. At either *formal critical point*, without assuming \(4a^4=1\) identically,
\[
 F(0,z_0)=-\frac{4a^4-1}{4a^2},\qquad
 F_{yy}=-4z_0,\quad F_{zz}=-4,\quad F_{yz}=0.
\]
The Hessian determinant is \(16z_0\), a unit at every odd prime, **including \(3\)**. The formal Morse/complete-square change of coordinates (requiring only division by 2 and unit coefficients) gives the node form
\[
 rs=(4a^4-1)\cdot\text{unit}.
\]
Thus each node has thickness \(v_p(4a^4-1)=v_p(Q)\). No singularity occurs on \(X=0\), where the special equation is \(Y^4-a^2Z^4\) and its partials cannot all vanish in odd characteristic. The plane model is a nodal connected quartic with dualizing \(\mathcal O(1)\) ample, hence it is stable. Since its entire degree-two canonical multiplication is the identity, its Petri cokernel vanishes. The two nodes are of type \(\Delta_0\), not \(\Delta_1\): no node separates the curve (indeed the plane quartic is integral; alternatively use its canonical embedding and two-node description).

### 1.3 Primes dividing \(v\): explicit potentially good reduction

Set \(b=v/u=1/a\); it has positive \(p\)-valuation. Over \(K_p(\sqrt b)\), write \(s^2=b\) and replace the generic plane coordinate \(Y\) by \(T=sY\). The same curve is given by an **integral** plane quartic
\[
 (bXZ-T^2)^2=X^4+Z^4.\tag{2}
\]
Its special fibre at \(b=0\) is the Fermat-type quartic
\[
 T^4=X^4+Z^4.
\]
The projective partial derivatives \(4T^3,-4X^3,-4Z^3\) have no common nontrivial zero for odd \(p\). Hence (2) is smooth and stable after an extension of degree at most two; its Petri map is an isomorphism, and both boundary terms vanish. **The quadratic extension is essential to the statement:** claiming a smooth stable model over the original \(\mathbb Q_p\) when \(v_p(b)\) is odd would be unjustified.

### 1.4 Remaining odd primes and normalized arithmetic degrees

If \(p\nmid uvQ\), the ordinary plane model is smooth by the same Jacobian computation. Since \(\gcd(u,Q)=1\) and odd prime divisors of \(v\) do not divide \(Q\), the cases above do not overlap. The global extension \(K=\mathbb Q(\sqrt{v/u})\) covers all odd denominator primes at once. Under further base change, node thicknesses and cokernel lengths multiply by the ramification index, while local residue-degree weights sum to the extension degree. Consequently the field-degree-normalized sums are exactly the two expressions in Theorem A, even if all dyadic places are subsequently stabilized over another extension.

## 2. Elementary global compensation: proof and optimality

For \(m\ne0\), write \(m_{\rm odd}=|m|/2^{v_2(m)}\). The crucial inequality is
\[
 \boxed{Q_{\rm odd}\ge u^2\ge u_{\rm odd}^2.}\tag{3}
\]
This has an extremely short proof **without estimates on heights or periods**:

* If \(v\) is odd, then \(Q\) is odd and
  \[
  Q_{\rm odd}=|2u^2-v^2|(2u^2+v^2)\ge 2u^2+v^2\ge u^2.
  \]
  The first factor is a nonzero odd integer.
* If \(v\) is even, then \(u\) is odd; write \(v=2w\). We have \(v_2(Q)=2\) exactly and
  \[
  Q_{\rm odd}=|u^2-2w^2|(u^2+2w^2)\ge u^2.
  \]
  Again the first factor is a nonzero odd integer.

Taking logarithms and substituting the actual stable odd-place totals yields
\[
 H_{\rm odd}=\log u_{\rm odd}\le\tfrac12\log Q_{\rm odd}
 =\tfrac14D_{0,\rm odd},
\]
as claimed. In particular
\[
 \boxed{H_{\rm odd}-2D_{0,\rm odd}
 \le-\frac74D_{0,\rm odd}.}\tag{4}
\]

This coefficient is asymptotically **optimal within this pencil**. Start from \((u_0,v_0)=(1,2)\) and iterate
\[
 u_{n+1}=3u_n+2v_n,\qquad v_{n+1}=4u_n+3v_n.
\]
Then \(v_n^2-2u_n^2=2\), \(u_n\) is odd, \(v_n\) even, \((u_n,v_n)=1\), and \(u_n\to\infty\). One has
\[
 Q_n=-4(2u_n^2+1),\quad
 H_{\rm odd}=\log u_n,\quad
 D_{0,\rm odd}=2\log(2u_n^2+1).
\]
Therefore \(H_{\rm odd}/D_{0,\rm odd}\to1/4\).

An auxiliary **height-sized boundary estimate** is also exact. Let
\[
 M=\max(2|u|,|v|).
\]
The same two parity cases give \(Q_{\rm odd}\ge M^2/4\). Hence
\[
 \boxed{D_{0,\rm odd}\ge4\log M-4\log2.}\tag{5}
\]
The coefficient 4 of \(\log M\) is asymptotically sharp on the Pell sequence. This is a **polynomial height** bound; it is not an identification of \(\log M\) with the metrized Faltings height \(h_F\).

## 3. The exact archimedean ledger term simplifies

The input correctly insisted that the rational-parameter ledger contains
\[
 J=\log\max(1,|v|/(2|u|)),\quad
 \Lambda_\infty=\log(M^4/|Q|).
\]
There is an additional exact simplification, using \(M=2|u|\max(1,|v|/(2|u|))\):
\[
 \boxed{\frac14\Lambda_\infty-J
  =\log(2|u|)-\frac14\log|Q|.}\tag{6}
\]
With the supplied correction
\[
 B_2=-\log2-v_2(u)\log2+\tfrac14v_2(Q)\log2,
\]
this proves
\[
 \frac14\Lambda_\infty-J+B_2
 =H_{\rm odd}-\frac18D_{0,\rm odd}
 \le\frac18D_{0,\rm odd}.\tag{7}
\]
Thus an estimate \(\Lambda_\infty/4\le2\delta+L+O(1)\) *in isolation* is unnecessarily strong as the next task **on this pencil**. In the exact arithmetic residual, the permitted odd finite boundary already pays the rational logarithmic spike, with the margin (4).

An important sign/provenance correction: \(B_2\) is **bounded above**, but **not bounded in absolute value**. Exactly,
\[
 B_2=\begin{cases}
 -(1+v_2(u))\log2,&v\ \text{odd},\\
 -\tfrac12\log2,&v\ \text{even}.
 \end{cases}\tag{8}
\]
For \(u=2^k,v=1\), it tends to \(-\infty\). A statement that \(B_2\) is a uniformly bounded correction without specifying the direction is false.

## 4. What can and cannot be done at 2: an exact lattice formula

The missing dyadic comparison is **genuine**, not merely a skipped sign convention. Both obvious integral models are nonreduced in characteristic two:

1. If \(v\) is odd, \(a\in\mathbb Z_2\). In the weighted model,
   \[
   U^2-(X^4+Z^4)=(U+(X+Z)^2)^2\pmod2.
   \]
   On \(X=1\), \(u_0+(1+z)^2\) is a **nonzero** square-zero function: it is nonzero by the monic \(\{1,y,u_0,yu_0\}\)-basis. Hence the special fibre is nonreduced, not stable, even though the two-chart Petri computation gives an integral model-index \(v_2(a)\).
2. If \(v\) is even, use the infinity presentation (2), after adjoining \(\sqrt b\). In characteristic two its special equation is
   \[
   (T+X+Z)^4=0,
   \]
   again nonreduced. The model has degree-two multiplication an isomorphism, but that is **not** the stable Petri map.

We can nevertheless isolate the missing correction *exactly*.

> **Lemma B (lattice-change identity).** Let \(E_0,F_0\) and \(E_{\rm st},F_{\rm st}\) be full lattices in the same generic vector spaces of ranks 3 and 6, with the same multiplication \(\nu:\mathrm{Sym}^2 E_K\to F_K\). Choose bases with
> \(e_{\rm st}=e_0A\), \(f_{\rm st}=f_0B\), \(A\in\mathrm{GL}_3(K)\), \(B\in\mathrm{GL}_6(K)\). Then
> \[
> v(\det\nu_{\rm st})=v(\det\nu_0)
> +4v(\det A)-v(\det B).\tag{9}
> \]
> This follows because \(\det\mathrm{Sym}^2(A)=(\det A)^4\). No inclusion between the lattices is assumed.

Use normalized \(v_2(2)=1\) after a sufficiently large finite extension, with normalized stable boundary multiplicities \(d_{i,2}\). Define
\[
 \Gamma_2=4v_2(\det A)-v_2(\det B)-2d_{1,2}
\]
relative to the weighted model when \(v\) is odd. Since \(\det\nu_0=\pm a\), its model-index is \(k=v_2(u)\). Therefore the **actual primitive** stable Petri contribution is
\[
 H_2=(k+\Gamma_2)\log2,
 \qquad \boxed{H_2+B_2=(\Gamma_2-1)\log2.}\tag{10}
\]
The entire unbounded elementary \(k\log2\) term **cancels exactly**. This identity does not assert \(\Gamma_2\) is bounded; determining it is precisely the remaining integral stable-lattice task.

When \(v\) is even, compare the stable Hodge and quadratic lattices to the infinity plane-quartic model (2), whose degree-two Petri map is an isomorphism. Put \(\Gamma_2^\infty=4v_2(\det A)-v_2(\det B)-2d_{1,2}\) relative to this model. Then
\[
 \boxed{H_2+B_2=(\Gamma_2^\infty-\tfrac12)\log2.}\tag{11}
\]
The two formulas are invariant under further field extension when the valuations are normalized. For a global number field, read them after taking the usual field-degree-normalized sums over primes above 2.

**Full signed residual, with the established terms visible.** Put \(L=-A\) as in the input and
\[
 \mathcal R=H-2D_0-2\delta-L.
\]
Then unconditionally as an identity of the ledger quantities (once the same geometric/metric normalizations are used),
\[
 \begin{split}
 \mathcal R={}&-\frac{15}{8}D_{0,\rm odd}
   +\Bigl(\frac14\Lambda_\infty-J-2\delta-L\Bigr)\\
   &+(B_2+H_2)-2D_{0,2}.\tag{12}
 \end{split}
\]
Replace \(B_2+H_2\) with (10) or (11) as appropriate. The new margin (4) also gives the simpler **rigorous upper reduction**
\[
 \boxed{\mathcal R\le-\frac74D_{0,\rm odd}
    +(H_2-2D_{0,2})-2\delta-L.}\tag{13}
\]
These formulas make explicit where the real remaining work sits: \(\Gamma_2\) or \(\Gamma_2^\infty\), the actual dyadic boundary \(D_{0,2}\), and the actual signed \(2\delta+L\) (with the appropriate field constant). There is **no** need to invent a new local Petri-contact invariant, reopen the boundary-power certificate, or require an isolated bound on \(\Lambda_\infty/4\).

## 5. Implications and next implementation gate

**Closed at paper level in this iteration:** (i) all odd places of the rational double-conic pencil are classified after an explicit quadratic extension; (ii) two-node thickness at \(p=3\) is included via the unit Hessian; (iii) the actual odd-place compensation inequality (A) is proved and asymptotically sharp; (iv) the dyadic candidate models are proved nonreduced; (v) the dyadic lattice-change/cancellation formulas (9)–(11) isolate the correction without pretending it is zero.

**Not closed:** stable models and integral Hodge/Petri lattices at 2; global \(\delta_F\) and analytic norm \(L\) with the required normalization; a curve-uniform arithmetic BMY inequality; or a Lean realization of these geometric arguments. In particular the 2-adic model-index \(v_2(a)\) **must not** be reported as the actual stable Petri index. The proposed separating-tail witness from the input is unrelated and remains unverified.

**Focused next gate:** compute the two comparisons \((A,B)\) and \(D_{0,2}\) for the weighted chart when \(v\) is odd and for the infinity chart when \(v\) is even. Once these are known, estimate exactly the *combined* residual in (12) (or the weaker goal furnished by (13)), retaining the original arithmetic thickness target unchanged. The metric work is then a signed comparison of \(2\delta_F+L\) against the remaining finite margin, not an isolated \(\Lambda_\infty/4\) problem.

## Reproducibility and provenance

Run `python verify_odd_compensation.py --bound 200 --pell-terms 8`. The accompanying `audit_results.json` records 24,463 coprime positive pairs, the factorization/boundary tests, the exact node critical-value and Hessian identities (SymPy), and the Pell family. The code is an **independent regression check**, not a substitute for the geometric arguments above. No Lean build, repository write, adversarial formal verification or stable-model computation at 2 is claimed.

Source notes: supplied `BINARY_QUARTIC_PETRI_GEOMETRY.md`, §§1–8; supplied long-form previous iteration; [Parshin certificate at `c557f3c`](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/c557f3c3607671341fc19ed2ed6c173e4d203b7a/docs/Parshin/PETRI_SUPPORT_CERTIFICATE_2026-10-10.md). Later work elsewhere in the repository was not used as a proof input.
