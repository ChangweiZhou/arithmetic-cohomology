# A thickness-version theorem for the genus-three double-conic pencil

**Research iteration, 9 October 2026.** Repository baseline: [`ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification` at `ce5739e17739718`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/ce5739e17739718).  The last unit-centre algebra was formalized there; the present arithmetic-family argument is **not** a new Lean proof and has not been committed.

## Main conclusion

Let \(a\ge2\) be a positive integer and let

\[
 C_a:\quad (a+1)(XZ-Y^2)^2+a(X^4+Y^4+Z^4)=0.
\]

The generic plane quartic is smooth of genus three. After a finite number-field extension on which it has semistable reduction, use the **thickness-weighted** stable boundary

\[
 D_{\rm thick}(C_a)=\frac1{[K:\mathbb Q]}\sum_{v\nmid\infty}
 \Big(\sum_{e\in E(\Gamma_v)}m_{v,e}\Big)\log Nv,
\]

and let \(h_F\) be the stable Faltings height, \(W=\widehat\omega_{\rm Ar}^2/[K:\mathbb Q]\) in the numerical-Noether convention, and \(\delta_\infty\) the normalized Faltings delta. All these are independent of further semistable base extension after the indicated normalizations.

**Theorem (family-level arithmetic thickness inequality, using standard moduli height theory).** Uniformly for integers \(a\ge2\),

\[
\boxed{\begin{aligned}
 h_F(C_a)&=\tfrac32\log(a+1)+O(1),\\
 D_{\rm thick}(C_a)&=13\log(a+1)+O(1),\\
 \delta_\infty(C_a)&=O(1),\\
 W(C_a)&=5\log(a+1)+O(1).
\end{aligned}}
\]

In particular there is an absolute constant \(C\), depending on the fixed genus-three metric convention but **not** on \(a\) or on the semistable extension, such that

\[
 \boxed{W(C_a)\le \tfrac5{13}D_{\rm thick}(C_a)+C,}
\]

and more precisely

\[
 \boxed{W(C_a)-3(D_{\rm thick}(C_a)+\delta_\infty(C_a))
       =-34\log(a+1)+O(1).}
\]

The coefficient \(5/13<3\) is much stronger than the requested demonstration. This is **not** a theorem for all genus-three curves and **not** Parshin's original *contracted/reduced-node* inequality. The argument invokes the standard proper stable-curve moduli stack, its Hodge/boundary model metrics, the Weil height machine, and the arithmetic Noether identity. Those background theorems are not reconstructed in the current Lean branch. Sections 1–3 give the proof and distinguish the exact algebra from the standard external geometry.

## 1. An explicit stable fibration over the quadratic parameter line

Put \(Q=XZ-Y^2\), \(G=X^4+Y^4+Z^4\). Introduce a parameter \(s\) with \(s^2=t\) and consider the weighted complete intersection

\[
 \mathscr C_s:\quad Q=sW,\qquad W^2=-G,
 \quad\text{in }\mathbb P(1,1,1,2).
\]

Away from \(s=0\), elimination of \(W\) gives the plane quartic \(Q^2+s^2G=0\). At \(s=0\) we obtain a double cover of the conic \(Q=0\), branched at the eight points cut out by \(G\). In conic coordinates \((X,Y,Z)=(u^2,uv,v^2)\) the branch form is

\[
 B(u,v)=u^8+u^4v^4+v^8.
\]

The dehomogenized polynomial has no repeated root: a common root of \(B(u,1)\) and \(4u^3(2u^4+1)\) would force \(u^4=-1/2\) and \(B(u,1)=3/4\ne0\). Thus the central fibre is **smooth hyperelliptic of genus three**. In the reciprocal chart \(r=1/s\), the equation is \(G+r^2Q^2=0\), with smooth Fermat-quartic fibre at \(r=0\).

For \(t=s^2\ne0\), the affine equation on \(Z=1\) is

\[
 F_t(x,y)=t(x^4+1)+x^2-2xy^2+(1+t)y^4.
\]

Its derivatives are

\[
 F_x=2x(2tx^2+1)-2y^2,
 \qquad F_y=4y((1+t)y^2-x).
\]

For \(y=0\), the simultaneous gradient equations force \(t=\pm1/2\) and \(x^2=-2t\). For \(y\ne0,t\ne-1\), they give \(x=(1+t)y^2\), \(2(1+t)x^2+1=0\), and \(x^2+2(1+t)=0\), forcing \(t=-1/2,-3/2\). The separate \(t=-1\) case has the point \([0:1:0]\). The projective chart at infinity supplies no additional points.

| Parameter \(t\) | Geometric ordinary nodes | Stable fibre |
|---|---:|---|
| \(1/2\) | 2 | Irreducible, normalization genus 1 |
| \(-1/2\) | 6 | Four lines, \(K_4\) dual graph |
| \(-1\) | 1 | Irreducible, normalization genus 2 |
| \(-3/2\) | 4 | Two smooth conics, four transverse intersections |

The Hessian determinants are nonzero at these points; in the affine chart their values are, up to nonzero algebraic conjugation, \(\pm16i\), \(\pm16\), \(\pm32i\), and \(\pm96\); at \([0:1:0]\) the affine Hessian is \(-4\). The parameter derivative \(\partial_tF_t=G\) is nonzero at every node. The nodes are therefore ordinary and transversely smoothed by \(t-t_0\). Since \(s\mapsto t=s^2\) is unramified at every nonzero \(s_0\), their smoothing order in the \(s\)-family is one.

The reducible fibres are stable: each of the four lines has three nodes, and each conic in the two-conic fibre has four. For the irreducible fibres the normalization genera follow from the arithmetic genus formula. Every node is nonseparating. There are two values of \(s\) over each nonzero \(t\). Thus the pullback of the stable boundary has degree

\[
 \boxed{\deg f^*\delta_0=2(2+6+1+4)=26,\qquad \deg f^*\delta_1=0.}
\]

This is a characteristic-zero stable family \(f:\mathbb P^1_s\to\overline{\mathcal M}_{3,\mathbb Q}\), not merely the nonreduced plane pencil. The weighted and reciprocal charts give its two limiting stable fibres. The equations, node list, Hessians and algebraic factorizations are checked in the accompanying script; the standard proper weighted-complete-intersection/adjunction and nodal-family facts are invoked as geometric theorems rather than being called new Lean results.

## 2. Petri divisor and function-field thickness inequality

On the weighted family the Hodge generators have degree one, \(X,Y,Z\), and a bicanonical basis may use \(X^2,XY,Y^2,YZ,Z^2,W\). Since \(XZ=Y^2+sW\), the matrix of

\[
 \mu:\operatorname{Sym}^2f_*\omega\longrightarrow f_*\omega^2
\]

has determinant \(s\) up to an everywhere invertible factor on the finite chart. At \(s\ne0\) it is invertible on the stable plane-quartic fibres; at \(s=\infty\) it is invertible in the reciprocal plane frame. Thus the hyperelliptic divisor has a **single simple contact**, at \(s=0\): \(\deg f^*\overline H_3=1\).

The Cornalba–Harris genus-three class relation, together with \(\delta_1=0\), gives

\[
 9\deg f^*\lambda=1+26=27,
 \qquad \boxed{\deg f^*\lambda=3.}
\]

Mumford's relation \(\kappa_1=12\lambda-\delta\) then gives

\[
 \boxed{\deg f^*\kappa_1=12\cdot3-26=10,\qquad
 \deg f^*(\kappa_1-3\delta)=10-78=-68.}
\]

This part is an **exact algebraic/geometric thickness theorem** for the whole one-parameter stable family, independent of any arithmetic height argument.

## 3. An arithmetic height lemma and the specialization theorem

The arithmetic transfer uses the following standard form of the height machine.

**Lemma (fixed stable-family height comparison).** Let \(f:B\to\overline{\mathcal M}_{g,\mathbb Q}\) be a morphism from a smooth projective curve, with \(L\) a line bundle on the stable moduli stack. Give \(L\) the integral model metric at finite places. Suppose a sequence of algebraic points \(b_n\in B(\overline{\mathbb Q})\) has all its complex conjugates in a fixed compact subset of the locus parametrizing smooth curves. If its archimedean metric is smooth there, then

\[
 h_{\bar L}(f(b_n))=h_{f^*L}(b_n)+O(1).
\]

At almost all nonarchimedean places both metrics come from the same fixed integral model. At the remaining finitely many places, the ratio of model metrics on the proper analytic curve \(B^{\rm an}\) is bounded by continuity and compactness. At infinity the ratio is bounded on the prescribed compact smooth locus. Dividing by the degrees of the number fields makes this comparison uniform even when the specialization fields vary. The same applies to the boundary line \(\mathcal O(\delta)\) and its canonical section: if the archimedean specializations avoid the boundary, its norm contributes only \(O(1)\), so the finite boundary intersection equals the boundary-line height up to \(O(1)\).

The underlying integral moduli stack is proper (stable reduction), and Hodge/boundary model metrics and their relation to the stable Hodge lattice/node thickness are standard moduli facts. This lemma is **not** a claim that the Hodge metric extends continuously to every complex nodal fibre: such an extension is unnecessary here because the chosen archimedean points remain near smooth \(s=\pm1\).

For integer \(a\ge2\), choose \(s_a\) with

\[
 s_a^2=\frac{a}{a+1}.
\]

Over \(\mathbb Q(s_a)\), the original curve \(C_a\) is the smooth fibre of \(\mathscr C_s\). The primitive polynomial of \(s_a\) is \((a+1)T^2-a\): it is irreducible since consecutive positive integers cannot both be squares, and its two roots have complex absolute value less than one. Therefore the absolute logarithmic Weil height is **exactly**

\[
 \boxed{h(s_a)=\frac12\log(a+1).}
\]

All complex conjugates \(s_a=\pm\sqrt{a/(a+1)}\) lie in a fixed compact interval separated from the singular parameters, tending to \(\pm1\), where \(Q^2+G=0\) is smooth. Consequently the lemma, \(\deg f^*\lambda=3\) and \(\deg f^*\delta=26\) give

\[
 h_F(C_a)=3h(s_a)+O(1),\qquad
 D_{\rm thick}(C_a)=26h(s_a)+O(1).
\]

The complex Faltings delta is bounded and continuous near the two smooth limit fibres, hence \(\delta_\infty(C_a)=O(1)\). In the fixed genus-three convention, numerical arithmetic Noether reads

\[
 12h_F(C_a)=W(C_a)+D_{\rm thick}(C_a)
   +\delta_\infty(C_a)-12\log(2\pi).
\]

Combining these four equalities proves the main theorem. In particular

\[
 W(C_a)-3(D_{\rm thick}(C_a)+\delta_\infty(C_a))
 = (12\cdot 3-4\cdot 26)h(s_a)+O(1)
 =-68h(s_a)+O(1)
 =-34\log(a+1)+O(1).
\]

**Proof-status clarification.** The height-machine lemma uses the published geometric stack and metric theory, rather than a new Lean implementation of an actual global semistable arithmetic family. The repo has the requisite polynomial/Petri determinant producers and formalized Noether *consumers*, but not the common integral moduli/metric adapters. The paper proof is complete under these standard external inputs; a fully self-contained Lean theorem is **not** claimed.

## 4. Independent finite-prime lower bound from the old K4 mechanism

For the original sequence \(a=5^{2m}\), a single bad-parameter factor already gives substantial thickness. Let \(q\ge7\) be prime with \(q\mid3a+1\), and put \(k=v_q(3a+1)\). Since \(a+1\) is a \(q\)-adic unit,

\[
 t+\tfrac12=\frac{3a+1}{2(a+1)}
\]

has valuation \(k\). The \(t=-1/2\) fibre is four transverse lines over an at most unramified quadratic extension, with six ordinary nodes. The Hessian and parameter derivative are units at \(q\), so each node has smoothing thickness \(k\), giving the exact normalized local contribution

\[
 \boxed{D_{{\rm thick},q}=6v_q(3a+1)\log q.}
\]

Because \(25^m\equiv1\pmod8\), \(v_2(3\cdot25^m+1)=2\). Also \(3a+1\) is a unit at 3 and 5. Thus **without any radical estimate**,

\[
 \boxed{D_{\rm thick}(C_{5^{2m}})
 \ge6\log\!\left(\frac{3\cdot5^{2m}+1}{4}\right).}
\]

This direct local estimate, combined with the Hodge-height asymptotic, is already sufficient to prove a thickness-version coefficient-three inequality for all sufficiently large \(m\):

\[
 W-3(D_{\rm thick}+\delta_\infty)
 \le -6\log a+O(1).
\]

It is weaker than the sharp family degree margin \(-34\log(a+1)\), but demonstrates why one nonseparating \(K_4\) stratum is enough in the **thickness** convention. The signed local arithmetic cost of the auxiliary unit-centre evaluation packet is not needed for this proof.

## 5. What this does and does not improve

| Result | Status |
|---|---|
| Degree \(\delta_0=26\), \(H=1\), \(\lambda=3\), \(\kappa_1=10\) on the characteristic-zero parameter line | Paper-level theorem; explicit algebra checked |
| Uniform \(h_F,D_{\rm thick},W\) asymptotics on \(a\ge2\) | Deduction from standard stable-moduli heights and Noether; not Lean end-to-end |
| Uniform thickness bound \(W\le\frac5{13}D_{\rm thick}+C\) for the family | Consequence, with a genuine nontrivial coefficient |
| Exact \(K_4\) local thickness contribution at primes \(q\ge7\mid3a+1\) | Algebraic local theorem, subject to the standard stable-node interpretation |
| Original Parshin inequality with reduced/contracted node count \(R\) | **Not proved**; its ledger retains \(3(D_{\rm thick}-R)\) |
| Uniform genus-three inequality for arbitrary \(C/K\) | **Not proved** |

The earlier unit-centre projection remains useful as an explicit integral evaluation producer, but its global archimedean metric is not needed to prove this **family-level thickness demonstration**. That is the main streamlining outcome: do not enlarge the Petri/Pluecker packet when the class, moduli-height and Noether methods already close the demonstration.

## 6. Focused next gate

The only prerequisite for claiming a *Lean-certified* arithmetic theorem is to connect the existing formalized finite quotient/Hodge determinants to **one actual classifying map** \(\mathbb P^1_s\to\overline{\mathcal M}_3\), its pulled-back stable Hodge and boundary line bundles, and their nonarchimedean model metrics. The desired Lean conclusion should be the exact geometric degrees \((3,26,10)\) first, followed by a height-machine theorem formulated with uniform constants. Do **not** take \(h_F=3h(s)+O(1)\) or \(D=26h(s)+O(1)\) as freely supplied numeric parameters without recording the standard geometric producer.

For the original reduced-node conjecture, the independent next task remains the correlated adelic evaluation estimate. This thickness-family proof should be kept as its strict geometric regression test, not relabeled as a solution to that conjecture.

### Sources and references

- Repository [unit-centre Lean scope](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/UNIT_CENTRE_2026-10-09.txt), and [thickness erratum](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-ramification/docs/Parshin/THICKNESS_ERRATUM_2026-10-09.md).
- Robin de Jong, *On the height of Gross--Schoen cycles in genus three*, sections 8--9 (Petri/Horikawa and modular divisor normalization): https://arxiv.org/abs/1711.02990.
- Deligne--Mumford, stable-curve moduli and properness; the standard Weil height machine and continuous model metrics on proper arithmetic moduli.
- Standard genus-three Cornalba--Harris hyperelliptic-divisor relation and Mumford \(12\lambda=\kappa+\delta\).

**Verification boundary:** `verify_thickness_demo.py` independently checks the algebraic factorizations, node positions/derivatives/Hessians, degree arithmetic and prime congruences. It does *not* prove the moduli stack, its model metrics, the semistable arithmetic models, or the global Arakelov Noether theorem.
