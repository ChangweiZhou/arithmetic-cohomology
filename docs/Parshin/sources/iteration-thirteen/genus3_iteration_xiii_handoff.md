# Genus 3 — Iteration XIII: a genuine six-dimensional moduli slice with an explicit transverse nodal boundary

**Research checkpoint:** October 8, 2026.  
**Repository:** [`ChangweiZhou/arithmetic-cohomology`](https://github.com/ChangweiZhou/arithmetic-cohomology), branch `codex/parshin-ramification`, commit [`ee75a67029c10a99fd13daa59a7166ee9c1c15c7`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/ee75a67029c10a99fd13daa59a7166ee9c1c15c7).  
**Status:** Exact symbolic audit plus complete classical algebraic arguments using standard étale/smoothing results; **not yet a Lean proof** of moduli dominance, nodal stability, or Hodge asymptotics. No GitHub writes performed.

## 1. Focus and relationship to the update

The GitHub update proves over Q that the six mixed quartic monomials provide a basis of the degree-four Jacobian quotient at the Fermat quartic. It explicitly **does not** prove dominance of the moduli map. We close that bridge classically by a 15-by-15 Jacobian computation, then construct a *very simple explicit stable nodal member inside the same slice* and a transverse smoothing whose node thickness is controllable at **every** prime p >= 7. This yields a clean analytic/arithmetic test case, not the genus-3 arithmetic BMY theorem.


### Concurrent GitHub update (read after the algebraic proof)

The shared branch advanced to [`2030d91f`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/2030d91f25d7f3c4064d5724dde06a86466aae35) during this iteration. Its `docs/COMPARISON_INJECTIVITY_AND_COMPACT_OPERATOR_2026-10-08.md` reports an actual **injective**, complex-linear algebraic-to-analytic H0 comparison and a separately verified compact-operator closed-range port. This is compatible analytic infrastructure, **not** a surjective GAGA comparison, not a Hodge norm isometry, and not a result about the nodal quartic in this report. The focused mathematical result below is unchanged by this concurrent commit.

## 2. Dominance by an explicit coefficient-map differential

For a field of characteristic different from 2, let

\[
F_{\boldsymbol a}=X^4+Y^4+Z^4+a X^2Y^2+bX^2Z^2+cY^2Z^2+dX^2YZ+eXY^2Z+fXYZ^2.
\]

Consider the polynomial coefficient map
\[
\Phi:\mathrm{GL}_3\times\mathbb A^6\to \mathbb A^{15},\qquad(g,\boldsymbol a)\mapsto F_{\boldsymbol a}\circ g.
\]
At \((I,0)\), its derivative in the 9 matrix entries is
\[
  (A_{ij})\longmapsto \sum_{i,j=0}^2 4A_{ij}X_i^3X_j,
\]
while the 6 parameter derivatives are exactly the six mixed monomials in the displayed definition. Every degree-four monomial is either one of the 9 distinct \(X_i^3X_j\) or one of the 6 distinct mixed terms. In the matching ordered monomial/coefficient bases,
\[
\boxed{d\Phi_{(I,0)}=\operatorname{diag}(4,\ldots,4,1,\ldots,1),\qquad \det d\Phi_{(I,0)}=4^9.}
\]
Thus \(\Phi\) is étale at \((I,0)\) and dominant in characteristic zero. A nonempty Zariski open subset of ternary quartics is linearly equivalent **over an algebraic closure** to a member of the six-parameter slice. Since smooth quartics form the nonhyperelliptic genus-three locus, the induced map from its smooth parameter locus to the genus-three moduli stack has dominant image (and is locally a versal map at the Fermat point). The highly nontrivial finite automorphism stabilizer at Fermat must not be discarded when passing to the coarse moduli space. Dominance does **not** imply that every rational quartic admits a rational coordinate normalization of this form, and does **not** propagate arithmetic inequalities from a one-dimensional subfamily.

The coefficient-map determinant is more elementary than formalizing the entire Kodaira–Spencer comparison first. To recover the standard abstract tangent interpretation, use the restricted Euler and normal sequences on a smooth plane quartic \(C\):
\[
0\to\mathcal O_C\to\mathcal O_C(1)^{\oplus3}\to T_{\mathbb P^2}|_C\to0,
\quad
0\to T_C\to T_{\mathbb P^2}|_C\to\mathcal O_C(4)\to0.
\]
Serre duality plus \(K_C=\mathcal O_C(1)\) yields \(H^1(T_{\mathbb P^2}|_C)=0\); Euler's identity puts the equation itself in the degree-four Jacobian ideal. Therefore \(H^1(T_C)\simeq \mathrm{Sym}^4/\langle X_j\partial_iF\rangle\), matching the six Lean coordinates.

## 3. An explicit one-nodal quartic *inside* the slice

Set
\[
\boxed{F_0(X,Y,Z)=X^4+Y^4+Z^4-XYZ(X+Y+Z).}
\]
This is precisely the slice point \((a,b,c,d,e,f)=(0,0,0,-1,-1,-1)\).

### Theorem (uniform node, no computational classification assumption)

Over every algebraically closed field of characteristic different from \(2,3,5\), the plane quartic \(F_0=0\) has **exactly one geometric singular point**, namely \([1:1:1]\), and it is an ordinary node. Consequently, the curve is geometrically irreducible and stable of arithmetic genus 3.

**Proof.** Put \(S=X+Y+Z\), \(P=XYZ\). If one coordinate vanishes, say \(Z=0\), then the other two partial derivatives reduce to \(4X^3\) and \(4Y^3\), which cannot vanish at a projective point in characteristic other than 2. Thus at a critical point \(P\ne0\).

For \(i=X,Y,Z\), the partial-derivative equation is
\[
4i^3=\frac Pi(i+S),\qquad\text{hence}\qquad 4i^4=P(i+S).
\]
Thus \(X,Y,Z\) are roots of \(Q(T)=4T^4-PT-PS\).

If all three are distinct, denote the fourth root of \(Q\) (with multiplicity) by \(r\). Comparison of cubic coefficients gives \(r=-S\). Comparing constant terms gives \(-PS=4Pr=-4PS\), hence \(3PS=0\). In characteristic other than 3, \(S=0\) because \(P\ne0\). Then \(r=0\). But comparing the linear coefficients gives \(-P=-4P\), again forcing \(3P=0\), contradiction.

If exactly two coincide, scale to \((X,Y,Z)=(1,1,r)\). The \(X\)-partial yields \(4=r(3+r)\), so \((r-1)(r+4)=0\). If \(r=-4\), the \(Z\)-partial yields \(4r^3-2r-2=-250=0\), impossible in characteristics other than 2 or 5. Therefore \(r=1\), contradicting the assumption that exactly two coincide. By symmetry this covers every pair. Hence any singular point has \(X=Y=Z\), i.e. is \([1:1:1]\), which directly satisfies \(F_0=F_{0,X}=F_{0,Y}=F_{0,Z}=0\).

In the chart \(Z=1\), put \(x=1+u\), \(y=1+v\). Exact expansion gives
\[
F_0(1+u,1+v,1)=5(u^2-uv+v^2)
 +(u+v)(4u^2-5uv+4v^2)+u^4+v^4.
\]
The Hessian of the quadratic part at \((0,0)\) is
\[
\begin{pmatrix}10&-5\\-5&10\end{pmatrix},\qquad\det=75=3\cdot5^2.
\]
It is invertible in the stated characteristics; the tangent cone factors into two distinct lines over the algebraic closure. Therefore the point is an ordinary node. Geometric irreducibility follows by Bézout: two positive-degree plane components would have additional intersections or intersection multiplicity greater than one, inconsistent with a sole ordinary node. Finally \(p_a=(4-1)(4-2)/2=3\), and adjunction gives \(\omega_{C_0}\cong\mathcal O_{C_0}(1)\), which is ample. Hence \(C_0\) is stable. \(\square\)

The accompanying exact SymPy checker independently finds the affine singular ideal \((x-1,y-1)\) over Q and verifies representative primes, but the above argument applies to **every** characteristic \(p\ge7\), not just the tested primes.

## 4. Transverse smoothing with exactly controlled node thickness

Consider the single slice parameter
\[
\boxed{F_t=F_0+tX^2Y^2.}
\]
At its unique node, \(\partial F_t/\partial t=1\). Since the node's Hessian is invertible away from \(2,3,5\), the local node-discriminant divisor is smooth and the line \(t\mapsto F_t\) meets it **transversely** at \(t=0\).

The critical point near the node can even be tracked using the symmetry \(X\leftrightarrow Y\). Write its affine coordinates as \((q(t),q(t))\). The two first derivatives agree there and vanish precisely when
\[
H(q,t):=(4+2t)q^2-3q-1=0
\]
near \(q(0)=1\). We have
\[
H(1,0)=0,\qquad H_q(1,0)=5,\qquad H_t(1,0)=2,
\quad q'(0)=-\frac25.
\]
The **exact polynomial identity**
\[
2F_t(q,q,1)=2-q^2(q+1)+q^2H(q,t)
\]
shows that the critical value \(h(t)=F_t(q(t),q(t),1)\) satisfies
\[
\boxed{h(0)=0,\qquad h'(0)=1,\qquad h(t)=t\cdot(1+O(t)).}
\]
The parametric formal Morse/ordinary-node lemma therefore yields, after an étale extension splitting the tangent directions, the completed local equation
\[
\boxed{UV=t\cdot \text{unit}.}
\]
Thus the node has smoothing thickness **one** along the formal \(t\)-disc.

**Arithmetic specialization.** Fix *any* rational prime \(p\ge7\) and any \(n\ge1\). Evaluate \(t=p^n\). The reduction of the curve modulo \(p\) is the fixed one-nodal \(F_0\); the Hensel critical point exists over \(\mathbb Z_p\), its critical value has valuation \(n\), and the local model is étale-locally \(UV=p^n\times\text{unit}\). There are no other geometric singularities in this reduction. The resulting quartic is therefore a stable curve over \(\mathbb Z_p\), with **local stable boundary length exactly \(n\)**. Its associated local logarithmic discriminant contribution is \(n\log p\). This is a statement at **the chosen prime**; it does not classify the global reductions at the other primes dividing the discriminant of the integer quartic \(F_{p^n}\).

There is no unspecified finite set of exceptional primes here: the only excluded residue characteristics are \(2,3,5\), appearing transparently in the elementary proof and Hessian determinant.

## 5. Integral Hodge frame and an exact residue for the next analytic iteration

For the relative plane-quartic family, adjunction gives \(\omega\simeq\mathcal O(1)\). The integral dualizing sections \(X,Y,Z\) can be changed by a **unimodular** matrix to the node-adapted frame
\[
\boxed{(Z,\ X-Z,\ Y-Z).}
\]
In the affine \(Z=1\) chart, the corresponding canonical differentials on a smooth fibre are
\[
\omega_0=\frac{dx}{(F_t)_y},\qquad
\omega_1=\frac{(x-1)dx}{(F_t)_y},\qquad
\omega_2=\frac{(y-1)dx}{(F_t)_y}.
\]
The last two have zero numerator at the node and extend to the normalization. The first acquires opposite simple residues. Writing the two tangent directions as \(u=\alpha v\), where \(\alpha=(1\pm\sqrt{-3})/2\), gives
\[
\operatorname{Res}(\omega_0)=\frac{\alpha}{5(2-\alpha)}
   =\pm\frac{\sqrt{-3}}{15},\qquad
\boxed{|\operatorname{Res}(\omega_0)|^2=\frac1{75}.}
\]
This is an *exact algebraic residue calculation*. A standard plumbing analysis should then yield a logarithmically divergent one-dimensional Hodge block, while the two differential sections vanishing at the node have finite limiting Gram matrix. We **do not** assert an unverified full Hodge determinant asymptotic or an arithmetic BMY inequality from this local calculation alone.

## 6. What to formalize next (one focused integration ticket)

1. Use the existing `FermatQuarticSlice` definitions to prove the missing **surjectivity** of the 9 coordinate-change directions onto the Jacobian-degree-four space. Combine with the six slice directions for an explicit linear equivalence \(\mathbb Q^9\times\mathbb Q^6\simeq\mathrm{Quartic}\), or use the 15-by-15 determinant \(4^9\). Standard étale/dominance can remain a clearly stated external theorem while this is put in Lean.
2. Add `FermatQuarticSlice/OneNode.lean` with the actual homogeneous equation and the **uniform** singularity classification valid in characteristic different from 2,3,5. Prefer the four-root argument above to Gröbner tables.
3. Add `FermatQuarticSlice/TransverseNode.lean` for the exact equation \(H(q,t)\), its critical-value identity, Hessian unit and local smoothing order; use a standard semistable nodal lemma for the formal chart.
4. Later instantiate the genuine Hodge pairing, graph delta asymptotic, and Arakelov Noether relation **for this explicit family**, tracking the residual bad primes rather than inferring a universal genus-three statement from the density of the slice.

### Status table

| Target | Current evidence |
|---|---|
| Six-dimensional polynomial Jacobian quotient at Fermat | Already kernel-proved on GitHub |
| Dominance via \(4^9\) determinant | Classical proof here; exact symbolic verification |
| Explicit unique node uniformly for \(p\ge7\) | Complete elementary argument here; exact CAS cross-check |
| Transverse smoothing, local thickness 1 or \(n\) | Algebraic/Hensel argument here; formal geometry not in Lean |
| Full integral/archimedean genus-three BMY estimate | **Not proved** |
| General genus-three inequality | **Not proved** |

**Reproduction:** `python genus3_iteration_xiii_verify.py`. The script saves an exact receipt. These checks support the manuscript but do not silently assume any unproved metric statement.
