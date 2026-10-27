# Correction to I.3.5: the sign branch and descent of the fibre-product components

Environment: Lean 4.28.0 with Mathlib `v4.28.0` (commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`). The result still has to be rechecked under your local 4.32.
Lean file: `RequestProject/SignComponentKernels.lean` (namespace `GateAKernels.SignDescent`, 134 lines, single import `Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point`).
Earlier reports and files are left unchanged. Everything outside the Lean file is marked **[Informal]**.

Notation:
- \(k\) is a field of characteristic 0, complete for a non-archimedean absolute value. \(\bar k\) is an algebraic closure (completed if needed).
- \(c\in k\) with \(0<|c|<1\), \(q=c^{2\ell}\), \(\ell\ge 2\).
- \(T=\mathbb G_m/q^{\mathbb Z}\), \(C=\mathbb G_m/c^{\mathbb Z}\), \(S'=\mathbb G_m/c^{\ell\mathbb Z}\).
- \(\rho:S'\to C\) is \(u\mapsto u\). \(p:C\to T\) is \(u\mapsto u^{2\ell}\). \(\psi_\zeta:S'\to T\) is \(u\mapsto \zeta u^2\).
- \(E\) is the nonsingular curve with generalized Weierstrass coefficients \(a_1,\dots,a_6\). \(V:\bar k^\times/q^{\mathbb Z}\xrightarrow{\sim}E(\bar k)\) is the analytic **group** isomorphism for the intended specialization.
- \(e=\mathrm{effLevel}\). By your existing checked theorem, **\(e=\ell\) holds for the intended specialization**. Below it is used as that available theorem, kept explicit, and not as an open assumption. The sign analysis is first done for general \(e\in\mathbb Z\), to show exactly what the \(x\)-equation alone gives.

---

## 1. The error in I.3.5 and its correction [Informal; Lean kernels cited]

I.3.5 went from \(x_E([e]V(\zeta u^2))=x_E(V(u^{2\ell}))\) to \((\zeta u^2)^e\equiv u^{2\ell}\pmod{q^{\mathbb Z}}\). That step is **wrong**, because \(x\) cannot tell \(P\) from \(-P\).

**Negation.** On the generalized Weierstrass curve, \(-(x,y)=(x,\,-y-a_1x-a_3)\) (Mathlib: `negY`). Fix \(x_0\). The \(y\) with \((x_0,y)\in E\) are the roots of
\[Y^2+(a_1x_0+a_3)Y-(x_0^3+a_2x_0^2+a_4x_0+a_6).\]
Their sum is \(-(a_1x_0+a_3)\), so the second root is exactly \(\mathrm{negY}(x_0,y)\). In any commutative ring,
\[(y_1-y_2)\,(y_1-\mathrm{negY}(x,y_2))=0\]
(**[Lean]** `y_factor`). Over a field this gives: for affine points, \(x(P)=x(Q)\iff P=Q\) or \(P=-Q\) (**[Lean]** `point_eq_or_eq_neg_of_X_eq`, using Mathlib's `Point.neg_some`).

On the Tate side, negation is \(w\mapsto w^{-1}\), since \(V\) is a group isomorphism. (For the Tate model, \(a_1=1\), \(a_3=0\), \(X(w^{-1})=X(w)\) and \(Y(w^{-1})=-Y(w)-X(w)\). A change of variables to \(E\) carries this to the general formula above.)

**Corrected implication (pointwise).**
\[x_E(V(w))=x_E(V(w'))\iff w'\equiv w^{\pm1}\pmod{q^{\mathbb Z}}.\]
So the hypothesis only gives, for each point \(u\),
\[\zeta^e u^{2e}\equiv u^{2\ell}\quad\text{or}\quad \zeta^e u^{2e}\equiv u^{-2\ell}\pmod{q^{\mathbb Z}},\]
and a priori the choice may depend on \(u\).

## 2. One global sign comes from the function field, not from pointwise choices [Informal; Lean kernels]

Let \(K_\zeta=k(S'_\zeta)\) be the function field of one irreducible component. Note that \(S'\) is a Tate curve with parameter \(c^\ell\), and by GAGA it is a geometrically irreducible algebraic curve.

Define two morphisms \(S'\to E\):
- \(\alpha=[e]\circ V\circ\psi_\zeta\), so \(\alpha(u)=V(\zeta^eu^{2e})\);
- \(\beta=V\circ p\circ\rho\), so \(\beta(u)=V(u^{2\ell})\).

Each gives a generic point \(P_\alpha,P_\beta\in E(K_\zeta)\). These are affine points because the maps are nonconstant.

**Proposition A.** If \(x\circ\alpha=x\circ\beta\) on a dense open (Zariski or rigid), then either \(\alpha=\beta\) or \(\alpha=-\beta\) as morphisms. That is, there is one global sign.

*Proof.* Rational functions on an irreducible curve that agree on a dense open are equal, so \(x(P_\alpha)=x(P_\beta)\) in the field \(K_\zeta\). By `point_eq_or_eq_neg_of_X_eq` over \(K_\zeta\), \(P_\alpha=\pm P_\beta\). Equal generic points mean equal morphisms. \(\square\)

The same holds in any integral domain, for example the normal ring \(B_\zeta\) (**[Lean]** `sign_global_of_domain`). Integrality enters only because \(B_\zeta\) is a domain inside \(K_\zeta\).

**Why a pointwise sign is not a field embedding.**
1. **Only two \(y\)-images exist.** A ring map \(k(E_Q)=k(x_Q)[y_Q]\to K\) that extends a given \(x_Q\mapsto X\) must send \(y_Q\) to a root in \(K\) of the Weierstrass quadratic over \(X\).
   - If \(K\) is a field there are exactly two roots, \(Y\) and \(\mathrm{negY}(X,Y)\). So there are exactly two embeddings, differing by \([-1]^*\).
   - Choosing a sign \(\varepsilon(u)\in\{\pm1\}\) point by point gives an element of \(K\) only if \(\varepsilon\) is regular. A regular \(\{\pm1\}\)-valued function is an idempotent, and on a connected component it is constant.
2. **In a general ring the sign is an idempotent.** Suppose \(2y_2+a_1x+a_3=y_2-\mathrm{negY}(x,y_2)\) is a unit, which holds away from the ramification points below. Then the solutions are exactly \(y_1=e\,y_2+(1-e)\,\mathrm{negY}(x,y_2)\) with \(e\) idempotent (**[Lean]** `sign_idempotent`, `y_eq_sign_mix`, built on the pure ring kernel `idem_of_mul_eq_zero`).
   - With only trivial idempotents there is one global sign (**[Lean]** `sign_global_of_connected`).
   - In a product of component fields, the sign is a vector of signs, one per component.
   - An explicit case: over \(\mathbb Q\times\mathbb Q\) on \(y^2=x^3+1\), the values \(y_1=(3,3)\) and \(y_2=(3,-3)\) both lie over \(x=(2,2)\), and \(2y_2\) is a unit, yet \(y_1\) is in neither branch (**[Lean]** `pointwise_sign_counterexample`).
3. **The sign is undefined at the ramification points.** At points with \(\beta(u)\in E[2]\) the two branches coincide, so no sign is defined there. These points are \(\{u:u^{4\ell}\in q^{\mathbb Z}\}/c^{\ell\mathbb Z}\), which is \(8\ell^2=\deg\beta\cdot\#E[2]\) points. They are exactly where \(\eta:=2y+a_1x+a_3\) vanishes on \(\beta\).
4. **The \(x\)-equation alone cannot fix the embedding.** Both embeddings \(\Phi\) and \(\Phi\circ[-1]^*\) satisfy the \(x_G\)-equation, because \(x\circ[e]\circ[-1]=x\circ[e]\).

## 3. Which branch occurs [Informal, rigorous]

Equality of morphisms is equality on \(\bar k\)-points, i.e. equality of maps \(\bar k^\times/c^{\ell\mathbb Z}\to\bar k^\times/q^{\mathbb Z}\). For \(m\in\mathbb Z\) write \(h_m(u)=u^m\).

**Lemma K.** For \(m\ne0\), the kernel of \(h_m\) is finite (at most \(m^2\) classes), while the source is infinite. Hence \(h_m\) is not trivial.

*Proof.*
- **Kernel.** Suppose \(u^m=c^{2\ell n}\). Then \(v(u)\in\frac{2\ell}{m}v(c)\mathbb Z\), and modulo \(\ell v(c)\mathbb Z\) this allows at most \(|m|\) classes. Fix a representative \(u_0\) in each class. Then \(z=u/u_0\) satisfies \(z^m\in c^{2\ell\mathbb Z}\). After multiplying by a power of \(c^\ell\), we may take \(v(z)=0\), which forces \(z^m=1\). So \(z\in\mu_{|m|}\).
- **Source.** The roots of unity inject into \(\bar k^\times/c^{\ell\mathbb Z}\), because \(c^{\ell\mathbb Z}\) contains no nontrivial element of absolute value 1. \(\square\)

**Proposition B.**
- \(\alpha=\beta\iff \zeta^e=1\) and \(e=\ell\).
- \(\alpha=-\beta\iff \zeta^e=1\) and \(e=-\ell\).

*Proof.* Evaluating at \(u=1\) gives \(\zeta^e\in q^{\mathbb Z}\cap\mu_\ell=\{1\}\), since \(|q^n|\ne1\) for \(n\ne0\). The remaining condition is \(h_{2e\mp2\ell}\equiv1\), and by Lemma K this forces \(e=\pm\ell\). The converse holds because \(\zeta^\ell=1\). \(\square\)

**Consequences.**
- The \(x\)-equation holds iff \(e=\pm\ell\). It cannot tell \(e\) from \(-e\), since \(x\circ[-e]=x\circ[e]\).
- **For \(e\ge1\), the negative branch never occurs globally**, for any \(\zeta\in\mu_\ell\) and any nonconstant \(u\). Pointwise it occurs only at the \(8\ell^2\) ramification points of §2.3, where the two branches coincide.
- With the available theorem \(e=\ell\), the positive branch holds identically on **every** component. So the sign vector is \((+,\dots,+)\). This is derived component by component, not chosen. The label identity \((tu^2)^\ell=u^{2\ell}\) for \(t^\ell=1\) is **[Lean]** `label_positive_branch`.

## 4. Corrected field equation, with both \(x\) and \(y\) [Informal]

Let \(K\) be either \(K_\zeta\), or the algebra of all components \(K_F=k(S')\otimes_k k[t]/(t^\ell-1)\) from §5. Set
\[X_t:=x_E(V(tu^2)),\qquad Y_t:=y_E(V(tu^2)),\qquad X_\beta:=x_E(V(u^{2\ell})),\qquad Y_\beta:=y_E(V(u^{2\ell})).\]
Here \(t\) is the label: \(t=\zeta\) on \(K_\zeta\), and the generic label on \(K_F\), where the equations below are meant component by component.

**Definition of the embedding.**
\[\Phi:\mathrm{QFieldX}=k(x_Q,y_Q)\to K,\qquad x_Q\mapsto X_t,\quad y_Q\mapsto Y_t.\]
\(\Phi\) is a ring map because \((X_t,Y_t)\) satisfies the equation of \(E\). It is injective on each component because \(X_\zeta\) is transcendental over \(k\).

**Equation needed for the original division-point embedding.** This is the point equation in \(E(K)\):
\[[e]\,(X_t,Y_t)=(X_\beta,Y_\beta),\]
which consists of two coordinate equations.
- \(x\): \(\Phi_e(X_t)/\Psi_e^2(X_t)=X_\beta\) (Mathlib: `WeierstrassCurve.Φ`, `WeierstrassCurve.ΨSq`).
- \(y\): \(y\big([e](X_t,Y_t)\big)=Y_\beta\), where \(y([e]P)\) is the group-law \(y\)-coordinate (\(\omega_e/\psi_e^3\) in the usual division-polynomial normalization).
  - Given the \(x\)-equation, the \(y\)-equation is equivalent to \(\eta([e]P_t)=\eta(P_\beta)\), with \(\eta=2y+a_1x+a_3\). This holds because \(\eta^2\) is a polynomial in \(x\), and \(\eta\) changes sign under negation.
  - So the \(y\)-equation is exactly "positive branch on every component".

**Proof for the intended specialization.** \(V\) is a homomorphism, \(e=\ell\) (available theorem), and \(t^\ell=1\). So
\[[\ell]V(tu^2)=V(t^\ell u^{2\ell})=V(u^{2\ell}),\]
and both coordinate equations hold. Then \(\Phi\) is an embedding over \(k(x_G,y_G)\), i.e. over \([e]:E_Q\to E_G\), and not merely over \(k(x_G)\).

The pieces that still have to be supplied by comparison are the same as before:
- (a) \(V\) as a group isomorphism matching the original marked \(E\);
- (b) identifying \(x(Q_n),y(Q_n)\) with \(X_t,Y_t\) **as a field identity**, not only at the marked points;
- (c) the analytic-to-algebraic comparison for \(S'\).

## 5. Fibre-product components, without assuming \(\mu_\ell\subset k\) [Informal]

Let \(F=T\times_{[\ell],T,p}C=\{(w,u):w^\ell\equiv u^{2\ell}\}\).

**Degrees.** \(F\to C\) is finite étale of degree \(\ell^2\). \(F\to T\) (the base, via \([\ell]\circ\mathrm{pr}_T=p\circ\mathrm{pr}_C\)) has degree \(2\ell^3\).

**Label.** Define \(\lambda(w,u)=wu^{-2}\bmod c^{2\mathbb Z}\). It is well defined: replacing \(u\) by \(cu\) multiplies \(\lambda\) by \(c^{-2}\), and replacing \(w\) by \(qw\) multiplies it by \(c^{2\ell}\).
- The condition \(\lambda^\ell\in c^{2\ell\mathbb Z}\) gives \(\lambda\in\mu_\ell c^{2\mathbb Z}/c^{2\mathbb Z}\cong\mu_\ell\). This is injective because \(\mu_\ell\cap c^{2\mathbb Z}=1\).
- So \(\lambda:F\to\mu_\ell\) is locally constant and Galois-equivariant (because \(c\in k\)), and \(\lambda^\ell=1\).

**Structure theorem.** The map
\[S'\times_k\mu_\ell\ \xrightarrow{\ \sim\ }\ F,\qquad (u',t)\mapsto(tu'^2,\ u'\bmod c),\qquad \mu_\ell=\operatorname{Spec}k[t]/(t^\ell-1),\]
is an isomorphism of \(k\)-curves.
- *Well defined:* replacing \(u'\) by \(c^\ell u'\) changes \(w\) by \(q\).
- *Injective:* \(u''=c^au'\) together with \(tu''^2\equiv tu'^2\) forces \(\ell\mid a\).
- *Surjective:* given \(w=tu^2c^{2a}q^b\), take \(u'=c^au\).
- On \(\bar k\)-points the map is Galois-equivariant, so it is defined over \(k\). No root of unity in \(k\) is used.

**Geometric components.** These are \(F_\zeta\cong S'\), one for each \(\zeta\in\mu_\ell(\bar k)\).
- Component maps: \(\mathrm{pr}_C|_{F_\zeta}=\rho\) (degree \(\ell\)) and \(\mathrm{pr}_T|_{F_\zeta}=\psi_\zeta\) (degree 2).
- Function field: \(\bar k(F_\zeta)=\bar k(S')\), with \(\mathrm{pr}_T^*f=f(\zeta u'^2)\) and \(\mathrm{pr}_C^*g=g(u')\).

**\(k\)-components.** These correspond to the monic irreducible factors \(g\mid t^\ell-1\) over \(k\), equivalently to the Galois orbits on \(\mu_\ell(\bar k)\) under the cyclotomic character.
- The component for \(g\) is \(F_g\cong S'\otimes_k k_g\), with \(k_g=k[t]/(g)\).
- Its function field is \(k_g(S')=k(S')\otimes_kk_g\). This is a field because \(k\) is algebraically closed in \(k(S')\).
- Its field of constants is \(k_g\). So for \(\deg g>1\) the component is irreducible over \(k\) but **not** geometrically irreducible.
- The factor \(t-1\) always gives a \(k\)-rational component, \(F_1\).

**Algebra that keeps all components.** The total ring of fractions is
\[K_F=k(S')\otimes_kk[t]/(t^\ell-1)=\prod_g k_g(S').\]
- It has dimension \(\ell\cdot\ell=\ell^2\) over \(k(C)\).
- The idempotents are \(e_g\). For example \(e_1=\tfrac1\ell\sum_{i<\ell}t^i\) (this uses characteristic 0), and over \(k(\mu_\ell)\), \(e_\zeta=\tfrac1\ell\sum_i(\zeta^{-1}t)^i\).

**Normalization.** \(F\) is smooth (it is étale over \(C\)), so \(F\) is its own normalization. For the transport ring:
\[B_F:=\text{integral closure of }k[x_G]\text{ in }K_F=\prod_gB_g=B_{S'}\otimes_kk[t]/(t^\ell-1).\]
Integral closure commutes with the étale extension \(k\to k_g\).
- Here \(x_G\mapsto X_\beta=x_E(V(u'^{2\ell}))\) does **not** involve \(t\). Only \(\Phi\) in §4 depends on the label.
- Apply the I.1 transport to each normal domain \(B_g\), then take the product. No component is dropped.

**Stabilizers** (actions on \(\pi_0(F_{\bar k})=\mu_\ell\)).
- **Deck group of \([\ell]\).** \(T[\ell]\cong\mu_\ell\times\langle c^2\rangle\) as \(k\)-group schemes; the splitting is defined over \(k\) because \(c\in k\). The group acts on labels through the \(\mu_\ell\) factor, and transitively. The stabilizer of each component is \(\langle c^2\rangle\cong\mathbb Z/\ell\), which acts on \(S'_\zeta\) as \(u'\mapsto cu'\), the deck group of \(\rho\).
- **Deck group of \(p\).** \(\mu_{2\ell}\) acts by \(\lambda\mapsto\varepsilon^{-2}\lambda\), again transitively. The stabilizer is \(\mu_2\), which acts as \(u'\mapsto-u'\), the deck group of \(\psi_\zeta\).
- **Galois.** \(\sigma(F_\zeta)=F_{\sigma\zeta}\). The stabilizer is \(\mathrm{Gal}(\bar k/k(\zeta))\), so \(F_\zeta\) descends exactly to \(k(\zeta)\).

**Marked points do not select a component.** The marked points \((v_j^2,v_j)\) all have label 1, so they lie on \(F_1\). That locates the marked point; it does not select a component. Projecting by \(e_1\) is a sheet deletion and is not done here. All statements above are for \(K_F\) and \(B_F\).

## 6. Scope

- \(F\), \(S'\) and \(B_F\) form an **analytic finite-étale candidate** built from Tate data. They are a different object from the original infinite-graph `CoveringCode` and its normalization.
- No map between them is built.
- The following are **not** claimed: the original identification, the source sheaf marking, a native \(A\)-action, canonical E/hJoint, or Gate A closure.
- The exponent-2 coordinate coefficients and the affine fraction kernel on \(S'\) are your team's construction and are not repeated here.

## Lean artifact

- **File:** `RequestProject/SignComponentKernels.lean`.
- **SHA256:** `cb4a9a3787c15aa9a950b2c067b6a8aef1e07ca8fcba7fe6a8bd0ab649d5b2f8`.
- **Build:** `lake build RequestProject.SignComponentKernels` reports "Build completed successfully" with no errors or warnings.
- **Checks:** the file contains no `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by`.

`#print axioms`:

| Declaration | Axioms |
| --- | --- |
| `idem_of_mul_eq_zero` | `propext`, `Quot.sound` |
| `label_positive_branch` | `propext` |
| `y_factor`, `sign_idempotent`, `y_eq_sign_mix`, `sign_global_of_connected`, `sign_global_of_domain`, `point_eq_or_eq_neg_of_X_eq`, `pointwise_sign_counterexample` | `propext`, `Classical.choice`, `Quot.sound` |

Not formalized: Lemma K and Propositions A and B (they need Tate uniformization and GAGA), and the descent in §5. Those parts are informal.
