# Picard A→B closure: global dualizing and Petri bases from one node

**Research checkpoint:** 9 October 2026. **Baseline:** \`codex/parshin-ramification@e48a1cb28c6b23c71f11cec352836135dee10c54\`. **Prohibition:** No theorem of Robin de Jong, in particular no special genus-three moduli form or Petri divisor theorem. This is a paper-level proof using general results on normalization, normal surfaces, relative duality, Riemann–Roch and cohomology/base change. It is **not** a new Lean-kernel certificate.

## The main structural advance

Once the actual global stable model **A** is built and the completed toric coordinate chart is identified with its local ring, the global Hodge and bicanonical statements **B** are consequences of one codimension-one extension theorem and the normalization exact sequences on the special fibre. There is no independent need to check regularity of the divided sections at every closed point, nor to import a genus-three Petri-index theorem.

### Theorem B (precise hypotheses and conclusion)

Let \(R\) be a complete DVR with residue characteristic \(p\ge5\), fraction field \(K\), and \(0\ne s\in\mathfrak m_R\). Let \(f:X\to\operatorname{Spec}R\) be a **proper, flat, integral, normal, Gorenstein, stable** genus-three curve with smooth nonhyperelliptic generic fibre \(C_K:y^3=x^4+x+t\). Suppose:

* the special fibre has exactly two smooth geometrically integral components \(M,T\) of genera 2 and 1, meeting transversely in a unique separating point \(P\);
* in the actual completed local ring at \(P\), after a permissible unramified residue extension, the equations are
  \[
  \widehat{\mathcal O}_{X,P}\simeq R[[U,V]]/(UV-s),\quad
  z=x-r=U^3,\quad y=\gamma U^2,\quad \gamma\in\widehat{\mathcal O}_{X,P}^{\times};
  \]
* the generic-fibre one-forms \(dz/y^2\), \(z\,dz/y^2\), \(dz/y\) are holomorphic (true for the smooth degree-4 Picard superelliptic curve), and the two genus-two main-component forms obtained below are independent.

Then the following are the **actual global sheaf sections**, not a merely postulated six-coordinate model:
\[
\theta_1=s\,dz/y^2,\quad \theta_2=z\,dz/y^2,\quad \theta_3=dz/y
\quad\in H^0(X,\omega_{X/R}),
\]
and
\[
B_0=\theta_1^2,\ B_1=\theta_2^2,\ B_2=\theta_2\theta_3,\ B_3=\theta_3^2,\
B_4=\theta_1\theta_2/s,\ B_5=\theta_1\theta_3/s
\quad\in H^0(X,\omega_{X/R}^{\otimes2}).
\]
The \(\theta_i\) form an \(R\)-basis of \(f_*\omega\), and the \(B_i\) form an \(R\)-basis of \(f_*\omega^2\). With these ordered bases,
\[
\operatorname{Sym}^2f_*\omega\ \xrightarrow{\nu}\ f_*\omega^2
\quad\text{has matrix}\quad
\operatorname{diag}(1,1,1,1,s,s),
\]
so that \(\operatorname{coker}\nu\simeq(R/(s))^{\oplus2}\), with length \(2v_R(s)\). Finally the integral Hodge frame \(\Theta=\theta_1\wedge\theta_2\wedge\theta_3\) satisfies \(\Theta=s\Omega\), where \(\Omega=(dz/y^2)\wedge(x\,dz/y^2)\wedge(dz/y)\).

### Proof: step 1 — only codimension one must be checked

On the toric completed chart put \(\eta=dU/U=-dV/V\), the invertible relative dualizing frame. Since \(z=U^3\), \(y=\gamma U^2\), and \(UV=s\), direct substitution gives the **regular** expressions
\[
\theta_1=3\gamma^{-2}V\eta,\quad
\theta_2=3\gamma^{-2}U^2\eta,\quad
\theta_3=3\gamma^{-1}U\eta,
\]
\[
B_4=9\gamma^{-4}U\eta^2,\qquad B_5=9\gamma^{-3}\eta^2.
\]
These expressions define elements of the completed stalk of \(\omega\) and \(\omega^2\). The completed local ring is faithfully flat over the actual local ring, so the rational sections are regular on some neighborhood of \(P\); in particular they are regular at the generic points of both special-fibre components. At every remaining codimension-one point (a horizontal point) the rational expressions are holomorphic on the smooth generic fibre. Thus they are regular at every height-one local ring of the normal surface \(X\).

Since \(\omega\) and \(\omega^2\) are invertible and hence reflexive, the codimension-one intersection criterion extends all five rational expressions to **global** sections. This uses normality and the actual sheaf, not only a formal coefficient calculation. References: Stacks Project, [normal reflexive sheaves, Tag 0AY6](https://stacks.math.columbia.edu/tag/0AY6) and [codimension-one intersection, Tag 0AVC](https://stacks.math.columbia.edu/tag/0AVC).

### Proof: step 2 — Hodge basis by the separating normalization sequence

Let \(C_0=M\cup_P T\). Its dualizing restrictions are
\[
\omega_{C_0}|_M\simeq \omega_M(P),\qquad
\omega_{C_0}|_T\simeq \omega_T(P).
\]
The normalization exact sequence identifies \(H^0(C_0,\omega_{C_0})\) with pairs of component differentials whose residues sum to zero. A meromorphic differential on a smooth proper component with only one possible simple pole has residue zero. Hence
\[
H^0(C_0,\omega_{C_0})\simeq H^0(M,\omega_M)\oplus H^0(T,\omega_T),
\quad \dim=2+1=3.
\]

Along \(M:V=0\), with \(U\) a uniformizer at \(P\), \(\theta_2=3\gamma^{-2}U\,dU\) and \(\theta_3=3\gamma^{-1}dU\), of orders 1 and 0, hence independent. Along \(T:U=0\), \(\theta_1=-3\gamma^{-2}dV\) is nonzero. Thus their reductions form a basis of the three-dimensional Hodge space. Relative duality and Grauert/base-change give \(f_*\omega\) locally free of rank three with base change; Nakayama makes the \(\theta_i\) an \(R\)-basis.

### Proof: step 3 — bicanonical basis by pole orders

The squared dualizing restrictions are
\[
\omega_{C_0}^2|_M\simeq\omega_M^2(2P),\qquad
\omega_{C_0}^2|_T\simeq\omega_T^2(2P).
\]
Riemann–Roch gives \(h^0(M,\omega_M^2(2P))=5\) and \(h^0(T,\omega_T^2(2P))=2\). The two branch leading coefficients of double poles must match, giving one nontrivial linear compatibility condition at the node, hence
\[
h^0(C_0,\omega_{C_0}^2)=5+2-1=6.
\]
On the main component, relative to the *regular* quadratic frame \((dU)^2\), the restrictions
\[
B_1,\ B_2,\ B_3,\ B_4,\ B_5
\]
have distinct respective orders \(2,1,0,-1,-2\). These five form a basis of \(H^0(M,\omega_M^2(2P))\). On the tail, \(B_0\) is a nonzero regular quadratic differential; \(B_5\) has a double pole with nonzero leading coefficient \(9\gamma(P)^{-3}\). Their restrictions span the two-dimensional \(H^0(T,\omega_T^2(2P))\), and the same local global section \(B_5\) gives the matching double-pole coefficient on both branches.

Any linear dependence of the six \(B_i\) restricts to a dependence of \(B_1,\ldots,B_5\) on \(M\), forcing their coefficients to vanish. Restricting the remainder to \(T\) forces the coefficient of \(B_0\) to vanish. Hence the six reductions form a basis. Since \(H^1(C_0,\omega_{C_0}^2)=H^0(C_0,\omega_{C_0}^{-1})^\vee=0\) (the dualizing sheaf is ample on a stable genus-three curve), cohomology/base-change makes \(f_*\omega^2\) locally free of rank six and Nakayama proves the stated basis. The Petri matrix and cokernel follow **without any special genus-three divisor theorem**.

## The local normalization producer needed by Theorem A

Let \(s=\varepsilon\pi^n\), \(n\ge1\), and write
\[
B_0=R[[z,q]]/(zq-s^3),\quad C=(1-q^2)H(z)\in B_0^\times.
\]
After an unramified residue extension, Hensel's lemma gives \(\gamma^3=C\). Let \(A_0=B_0[y]/(y^3-z^2C)\), and \(T=R[[U,V]]/(UV-s)\), with \(z=U^3,\ q=V^3,\ y=\gamma U^2\).

**Domain and normality for every \(n\), even when the residue characteristic divides \(n\).** Rescale the unit \(\varepsilon\). Let \(S=R[[a,b]]/(ab-\pi)\). This is a two-dimensional regular local ring. Give it a \(\mathbb Z/n\mathbb Z\)-grading with \(\deg a=1,\deg b=-1\). The degree-zero subring \(S_0\) is exactly \(T_n=R[[U,V]]/(UV-\pi^n)\), via \(U=a^n,\ V=b^n\). The monomial identification is valid for completed series: every monomial \(a^i b^j\) of degree zero has \(i-j\equiv0\pmod n\), and powers of \(ab=\pi\) reduce it to a monomial in \(a^n\) or \(b^n\); completion handles infinite sums. Since \(S\) is normal and a domain, any \(x\in\operatorname{Frac}(S_0)\) integral over \(S_0\) lies in \(S\). Write \(x=\sum_{r\in\mathbb Z/n}x_r\). Multiplication by a nonzero denominator from \(S_0\) shows \(x_r=0\) for \(r\ne0\); thus \(x\in S_0\). Hence \(T\) is a normal domain without inverting \(n\). Alternatively it is a hypersurface satisfying \(S_2\), and is regular away from the closed point, so \(R_1\).

**Injectivity.** In \(T\), use the \(\mathbb Z/3\mathbb Z\)-grading induced by \(\deg U=1,\deg V=-1\). Its degree-zero subring is \(B_0\). The monic cubic algebra \(A_0\) is free over \(B_0\) with basis \(1,y,y^2\), and these map into distinct components of degrees \(0,2,1\): \(1,\gamma U^2,\gamma^2U^4\). Since \(T\) is a domain, this makes \(A_0\to T\) injective. **Birationality** follows from \(U=z\gamma/y\), \(V=s/U\). **Finiteness** of the entire formal series map is the already kernel-checked \`PicardToricIntegration.CompletedChart.completedCoverMap_finite\`, based on nine-summand formal-series decomposition. Thus \(T\) is the **actual integral closure of the completed cubic cover**, not just an isomorphic-looking normal candidate. Finiteness/excellent completion transfer it to the local normalization of the global blowup (Stacks Project [Tag 035E](https://stacks.math.columbia.edu/tag/035E), [Tag 0BG4](https://stacks.math.columbia.edu/tag/0BG4)).

### Remaining global A construction

Define \(B=\operatorname{Bl}_{(z,s^3)}\mathbf P^1_R\) and \(X=\operatorname{Norm}_{K(C_t)}B\). Excellence makes the relative normalization finite; finite over the proper blowup yields properness. The integral model is \(R\)-torsion-free, hence flat. The completed node computation above gives \(UV=s\). Existing tail Jacobian, main-branch and infinity checks from \`PicardToricIntegration.LocalCharts\` plus Kummer irreducibility and Riemann–Hurwitz identify exactly the two smooth components \(M,T\) of genera \(2,1\), with one node, hence a stable special fibre. These global scheme identification/gluing statements are part of the paper-level argument but **not constructed as Lean Schemes**.

## Revised actual Lean acceptance gates

1. **A/normality:** Prove the explicit \`IsDomain\` and \`IsIntegrallyClosed\` instances for the completed \`SeriesNode s\` (or the invariant-ring realization), not an interface taking them as assumptions. The existing \`completedCoverMap_finite\` is available.
2. **A/embedding:** Prove the actual completed \(B_0\to T\) grading decomposition and injectivity of \`CompletedCover\to SeriesNode s\`; combine with \`UnitRecovery\` to obtain its fraction-field equivalence.
3. **A/global:** Construct the proper blowup and finite normalization as Schemes and identify all local charts, then the Gorenstein stable structure.
4. **B/automatic extension:** Develop once the codimension-one/reflexive extension bridge for rational sections of invertible sheaves on normal integral schemes. Apply it to the five displayed toric coefficients, rather than independently proving global regularity in every chart.
5. **B/base change:** Establish the actual Hodge and bicanonical normalization sequences and use cohomology/base change to derive the bases and geometric Petri matrix. An abstract \`diag(1,1,1,1,s,s)\` in a separate module is **not** sufficient.
6. **C:** Only after A/B, instantiate the already formalized direct Deligne tensor section and its arithmetic degree/metric continuity. The thickness and contracted/reduced counts remain distinct.

**Scope:** This closes the mathematical implication *A plus toric chart ⇒ B* with a complete codimension-one and special-fibre argument, and supplies a stronger local normality/injectivity proof for A. It does **not** claim A or B have been kernel-certified on actual Schemes, nor does it prove the Picard arithmetic inequality unconditionally.
