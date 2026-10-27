# Global contraction of a subdivided formal nodal chain \(F_r\to F_{r^e}\)

**Scope.** This document constructs the global morphism and gives exact statements and hypotheses for properness, the
generic fibre, the special fibre, equivariance and quotients. It does **not** construct canonical E, hJoint, an
original formal model, a marked covering fibre, or any sheaf gluing beyond the two chains defined below. Local chart maps
and their interior-overlap agreement are not recomputed (§2.2 only cites them).

**What is machine-checked and what is not.**
- **Machine-checked** (Lean 4.28.0, Mathlib `v4.28.0`, commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`): only the
  polynomial-level (uncompleted) algebra in `RequestProject/NodalContraction.lean`, listed in §9. That covers
  torsion-freeness of the charts, the blow-up chart rings with exact identification of the \(r\)-torsion, the
  cross-block overlap identities, and the combinatorial "which shifts descend" lemma.
- **Not machine-checked**: everything about completions, formal schemes, gluing, properness, adic generic fibres,
  cohomology and quotients. These are written derivations, marked **(derivation)**. Where they rely on standard
  results (EGA/SGA-type facts about noetherian formal schemes, Huber adic spaces), this is said explicitly.
- The file has not been compiled under your local Lean/Mathlib 4.32; that check is still needed.

---

## 0. Hypotheses and notation

**Standing hypotheses (H).**
- **(H1)** \(A\) is a noetherian ring.
- **(H2)** \(A\) is \((r)\)-adically complete and separated.
- **(H3)** \(r\) is a nonzerodivisor of \(A\), and \(A\neq0\).
- **(H4)** \(e\ge2\) is an integer.

**Consequences of (H).**
- \(r\) is not a unit: otherwise \(A/r^nA=0\) for all \(n\), and (H2) gives \(A=\varprojlim A/r^n=0\).
- So \(A/rA\neq0\), \(r\) is topologically nilpotent, and \(A[1/r]\neq0\) by (H3).
- The \((r^e)\)-adic and \((r)\)-adic topologies coincide.

**Not assumed.** \(A\) need not be a domain, normal, reduced, regular or a DVR, and \(r\) need not be a uniformizer,
prime or irreducible. \(A/r\) may be non-reduced (e.g. \(A=\mathbb Z_p\), \(r=p^2\)) or reducible (e.g.
\(A=k[[s,t]]\), \(r=st\)). No extra hypothesis beyond (H) is needed for anything in §§1–5. §5 additionally takes as
input an action that must be **given**.

**Rings.** All restricted power series rings are \((r)\)-adic, and \(\langle\ \rangle\) denotes the \(r\)-adic completion.
- \(O_i=A\langle x_i,y_i\rangle/(x_iy_i-r)\) and \(U_i=\mathrm{Spf}\,O_i\).
- \(B_k=A\langle X_k,Y_k\rangle/(X_kY_k-r^e)\) and \(V_k=\mathrm{Spf}\,B_k\).
- \(A\langle T^{\pm1}\rangle=A\langle T,S\rangle/(TS-1)\) is the ring of restricted Laurent series
  \(\sum_{n\in\mathbb Z}a_nT^n\) with \(a_n\to0\) as \(|n|\to\infty\).

**Uses of the hypotheses.**
- (H1) is used for exactness and flatness of completion, coherent cohomology of affine formal schemes, the
  properness criterion, and the identification of formal blow-ups with completed algebraic blow-ups.
- (H3) is used for every torsion-freeness and cancellation statement: chart rings are \(r\)-torsion-free, charts
  inject into their unit-opens, torsion is identified in the blow-up charts, and coefficients are unique in the
  computation of \(f_*\mathcal O\).
- (H2) makes \(\mathrm{Spf}\) and restricted power series behave as stated.

---

## 1. The two chains

### 1.1 Completed unit-opens (derivation; the algebraic core is checked in Lean)

The formal unit-open \(D(y_i)\subset U_i\) is \(\mathrm{Spf}\,O_i\langle 1/y_i\rangle\), where
\(O_i\langle1/y_i\rangle=O_i\langle z\rangle/(y_iz-1)\) is the **completed** localization. This is not the ordinary
`Localization.Away`.

Then
\[O_i\langle 1/y_i\rangle=A\langle x,y,z\rangle/(xy-r,\;yz-1)=A\langle y^{\pm1}\rangle ,\]
because \(x-rz=x(1-yz)+z(xy-r)\) lies in the ideal, so \(x=rz=ry^{-1}\) is eliminated. Likewise
\(O_i\langle1/x_i\rangle=A\langle x_i^{\pm1}\rangle\), \(B_k\langle 1/Y_k\rangle=A\langle Y_k^{\pm1}\rangle\) (with
\(X_k=r^eY_k^{-1}\)), and \(B_k\langle1/X_k\rangle=A\langle X_k^{\pm1}\rangle\).

**Torsion-freeness.**
- For any nonzerodivisor \(c\), the ring \(A[x,y]/(xy-c)\) embeds in \(A[T^{\pm1}]\). This is `nodeChart_injective`
  from the earlier kernel file `NodeChartFlatness.lean`, valid over any commutative ring.
- Hence \(r\) is a nonzerodivisor on it (Lean: `nodeChart_mul_eq_zero`).
- Completion is flat over the noetherian ring \(A[x,y]/(xy-c)\) (H1). So \(O_i\) and \(B_k\) are \(r\)-torsion-free, and
  \(O_i\to A\langle y_i^{\pm1}\rangle\) is injective. In the second statement the coefficient of \(y^{-n}\) is
  \(r^na_n\), so (H3) applies.
- Both chains are therefore **admissible** formal \(A\)-schemes in Raynaud's sense: locally topologically of finite
  type and \(r\)-torsion-free.

### 1.2 Gluing data and cocycle (derivation)

**\(F_r\).** The gluing datum is:
- \(U_{i,i+1}=D(y_i)\subset U_i\) and \(U_{i+1,i}=D(x_{i+1})\subset U_{i+1}\);
- \(\psi_{i}:D(x_{i+1})\xrightarrow{\sim}D(y_i)\), given on rings by \(x_{i+1}\mapsto y_i^{-1}\), \(y_{i+1}\mapsto ry_i\).
  This is well defined since \(y_i^{-1}\cdot ry_i=r\), and it is an isomorphism
  \(A\langle x_{i+1}^{\pm1}\rangle\cong A\langle y_i^{\pm1}\rangle\);
- \(U_{ij}=\emptyset\) for \(|i-j|\ge2\).

**Cocycle condition.** The only possible triple intersection inside \(U_i\) is
\(U_{i,i+1}\cap U_{i,i-1}=D(y_i)\cap D(x_i)=D(x_iy_i)=D(r)\).
- On \(\mathrm{Spf}\) this is **empty**, because \(r\) is topologically nilpotent: the underlying space is
  \(\mathrm{Spec}(O_i/r)\), where \(r=0\).
- So all cocycle conditions are vacuous, and \(F_r\) exists as a formal scheme with \(U_i\cap U_j=\emptyset\) for
  \(|i-j|\ge2\).
- **Caution.** The same datum over \(\mathrm{Spec}\,A\), without completion, is **not** a gluing datum, since
  \(D(r)\ne\emptyset\) there. No algebraization is used or claimed.

**Generic torus convention.** The rational map \(x_{i+1}=y_i^{-1}=x_i/r\) is used throughout. With a global torus
coordinate \(T:=x_0\), this gives \(x_i=r^{-i}T\) and \(y_i=r^{i+1}T^{-1}\).

**\(F_{r^e}\).** The same construction applies with \(V_k\), \(X_{k+1}=Y_k^{-1}\), \(Y_{k+1}=r^eY_k\), and coarse torus
coordinate \(S:=X_0\), so \(X_k=r^{-ek}S\).

**Separatedness, finiteness and special fibre.**
- Both chains are separated. A noetherian formal scheme is separated iff its reduction modulo an ideal of definition
  is. Modulo \(r\), \(O_i/r\otimes O_{i+1}/r\to (A/r)[y_i^{\pm1}]\) is onto, since \(y_i\) and \(x_{i+1}=y_i^{-1}\) are
  hit. Nonadjacent intersections are empty.
- They are locally of finite type, quasi-separated and **not quasi-compact**.
- Special fibre of \(F_r\) over \(A/r\): \((F_r)_0\) is glued from \((A/r)[x_i,y_i]/(x_iy_i)\).
  - The **line** \(C_i\) is the closed subscheme \(\{x_i=0\}\subset U_{i,0}\) glued with \(\{y_{i+1}=0\}\subset U_{i+1,0}\).
    It is isomorphic to \(\mathbb P^1_{A/r}\), with affine coordinates \(y_i\) and \(x_{i+1}=y_i^{-1}\).
  - The **node section** \(p_i=\{x_i=y_i=0\}\cong\mathrm{Spec}(A/r)\) is \(C_{i-1}\cap C_i\).
  - \((F_r)_0=\bigcup_{i\in\mathbb Z}C_i\).
- Similarly \((F_{r^e})_0=\bigcup_kD_k\), with \(D_k\cong\mathbb P^1_{A/r}\) and node sections \(P_k=D_{k-1}\cap D_k\).

**Component terminology.**
- If \(A/r\) is a field, the \(C_i\) are exactly the irreducible components and \((F_r)_0\) is reduced.
- In general, the irreducible components of \(C_i\cong\mathbb P^1_{A/r}\) are \(\mathbb P^1_{Z}\) for the finitely many
  irreducible components \(Z\) of \(\mathrm{Spec}(A/r)\).
- \((F_r)_0\) is reduced iff \(A/r\) is reduced, since \((A/r)[x,y]/(xy)\) is free over \(A/r\).
- Below, "line" always means the relative line \(C_i\) or \(D_k\). Statements about irreducible components are
  obtained by multiplying by the components of \(\mathrm{Spec}(A/r)\).

---

## 2. Task 1: the global morphism \(f:F_r\to F_{r^e}\)

### 2.1 Local maps

For \(i=ek+j\) with \(0\le j\le e-1\), let \(\varphi_i:B_k\to O_i\) be given by
\[X_k\mapsto r^jx_i,\qquad Y_k\mapsto r^{e-1-j}y_i .\]
- It is well defined, since \(r^jx_i\,r^{e-1-j}y_i=r^{e-1}\cdot r=r^e\).
- It is continuous: a restricted power series ring maps to any complete \(A\)-algebra by sending the variables to
  arbitrary elements.
- It is \(A\)-linear and **adic**: \(r^eO_i\) is an ideal of definition of \(O_i\).

Let \(f_i:U_i\to V_k\hookrightarrow F_{r^e}\). In Lean, the polynomial version is `blockMap j l`, with \(l=e-1-j\).

### 2.2 Overlaps

A morphism out of \(F_r\) is a family \((f_i)\) that agrees on every \(U_i\cap U_j\), because morphisms glue along
arbitrary open covers. By §1.2 only \(U_i\cap U_{i+1}=D(y_i)=D(x_{i+1})\) is nonempty. Triple intersections are empty,
so no further cocycle check is needed for morphisms.

- **Interior overlaps** (\(j\le e-2\), so \(i\) and \(i+1\) lie in the same block \(k\)). Here \(f_i\) and \(f_{i+1}\)
  both land in \(V_k\), and the coordinate values agree. This was done locally and is not repeated. For the record,
  both send \(X_k\mapsto r^{j+1}y_i^{-1}\) and \(Y_k\mapsto r^{e-1-j}y_i\).
- **Cross-block overlap** (\(i=ek+e-1\) and \(i+1=e(k+1)\)). The two maps land in **different** charts and are
  compared through the coarse transition, never by equating \(B_k\) with \(B_{k+1}\):
  - \(\varphi_i(Y_k)=y_i\) is a unit on \(D(y_i)\). So \(f_i|_{D(y_i)}\) factors through \(D(Y_k)\), with ring map
    \(A\langle Y_k^{\pm1}\rangle\to A\langle y_i^{\pm1}\rangle\), \(Y_k\mapsto y_i\). Then
    \(X_k=r^eY_k^{-1}\mapsto r^ey_i^{-1}=r^{e-1}x_i\), which is consistent.
  - \(\varphi_{i+1}(X_{k+1})=x_{i+1}\) is a unit on \(D(x_{i+1})\). So \(f_{i+1}|_{D(x_{i+1})}\) factors through
    \(D(X_{k+1})\), with \(X_{k+1}\mapsto x_{i+1}\).
  - The coarse transition identifies \(D(Y_k)\) with \(D(X_{k+1})\) by \(X_{k+1}=Y_k^{-1}\), and the fine transition
    gives \(x_{i+1}=y_i^{-1}\). Both composites send \(Y_k\) (\(=X_{k+1}^{-1}\)) to \(y_i\) (\(=x_{i+1}^{-1}\)), and
    \(Y_{k+1}=r^eY_k\mapsto r^ey_i=r^{e-1}y_{i+1}\). So they agree.
  - Lean: `crossBlock_left` and `crossBlock_right` state exactly these two identities at the polynomial level, with
    \(T=y_i=Y_k\) as the common overlap coordinate. Completion is functorial, so they persist.
- **Nonadjacent pairs and higher intersections** are empty, so there is nothing to check.

Hence there is a unique morphism of formal schemes \(f:F_r\to F_{r^e}\) with \(f|_{U_i}=f_i\). It is adic, locally of
finite type and an \(A\)-morphism. **(derivation; the overlap identities are checked in Lean)**

### 2.3 Inverse images of coarse charts (derivation)

The basic rule is \(f_i^{-1}(D(g))=D(\varphi_i(g))\). In \(\mathrm{Spf}\), \(D(r^ah)=\emptyset\) for \(a\ge1\).

For \(i=ek+j\), \(f_i\) lands in \(V_k\). Its inverse images are:

| fine index | \(f_i^{-1}(V_k)\) | \(f_i^{-1}(V_{k+1})=f_i^{-1}(D(Y_k))\) | \(f_i^{-1}(V_{k-1})=f_i^{-1}(D(X_k))\) |
|---|---|---|---|
| \(j=0\) | \(U_i\) | \(D(r^{e-1}y_i)=\emptyset\) | \(D(x_i)\) |
| \(1\le j\le e-2\) | \(U_i\) | \(\emptyset\) | \(\emptyset\) |
| \(j=e-1\) | \(U_i\) | \(D(y_i)\) | \(D(r^{e-1}x_i)=\emptyset\) |

\(V_{k'}\cap V_k=\emptyset\) for \(|k'-k|\ge2\).

**Proposition 2.3.** Let \(W_k:=U_{ek}\cup U_{ek+1}\cup\dots\cup U_{ek+e-1}\), a block of \(e\) consecutive fine charts.
Then:
1. \(f^{-1}(V_k)=W_k\).
2. The boundary unit-opens are \(f^{-1}(V_k)\cap U_{ek-1}=D(y_{ek-1})\) (which equals \(D(x_{ek})\subset U_{ek}\)) and
   \(f^{-1}(V_k)\cap U_{e(k+1)}=D(x_{e(k+1)})\) (which equals \(D(y_{ek+e-1})\subset U_{ek+e-1}\)). All other
   \(U_i\) with \(i\notin[ek,ek+e-1]\) meet \(f^{-1}(V_k)\) trivially.
3. \(f^{-1}(D(X_k))=D(x_{ek})\), \(f^{-1}(D(Y_k))=D(y_{ek+e-1})\), and
   \(f^{-1}(V_k\cap V_{k+1})=D(y_{ek+e-1})=D(x_{e(k+1)})\).
4. Over \(D(X_k)\) and \(D(Y_k)\), \(f\) is an isomorphism: \(A\langle X_k^{\pm1}\rangle\to A\langle x_{ek}^{\pm1}\rangle\),
   \(X_k\mapsto x_{ek}\), and \(A\langle Y_k^{\pm1}\rangle\to A\langle y_{ek+e-1}^{\pm1}\rangle\), \(Y_k\mapsto y_{ek+e-1}\).

So the inverse image of a coarse chart is **not** one fine chart. It is the block \(W_k\) of \(e\) fine charts, whose two
outer unit-opens are the overlaps with the neighbouring blocks.

---

## 3. Task 2: \(f\) is a proper admissible formal blow-up, an isomorphism on generic fibres, contracting \(e-1\) lines per node

### 3.1 Explicit blow-up sequence over one coarse chart, with torsion cancellation

Fix \(k\) and drop it from the notation, so \(B=A\langle X,Y\rangle/(XY-r^e)\).

**Basic step (Lean-checked algebra, derivation for completion).** Let \(n\ge1\) and \(C_n=A\langle u,Y\rangle/(uY-r^{n+1})\).
Blow up the open ideal \((u,r)\), which contains \(r\). The formal blow-up of an open ideal is the completion of the
algebraic blow-up of \(\mathrm{Spec}\,C_n\) (H1; blow-up algebras commute with the flat map from the polynomial chart to
its completion). It has two charts.

- **\(u\)-chart** \(D_+(u)\). Write \(w=r/u\). The affine blow-up algebra is \(C_n[w]/(uw-r)\) modulo \(u\)-power torsion.
  Since \(u\mid r^{n+1}\) and \(r=uw\) there, \(u\)-power torsion equals \(r\)-power torsion.
  - Lean (`xChartToFine_surjective`, `xChartToFine_eq_zero_iff`, `xChartToFine_eq_zero_iff_pow`): the map
    \(A[u,Y,w]/(uY-r^{n+1},uw-r)\to A[x,y]/(xy-r)\), \(u\mapsto x\), \(Y\mapsto r^ny\), \(w\mapsto y\), is onto, and its
    kernel is exactly the \(r\)-torsion, which equals the \(r^\infty\)-torsion.
  - The torsion is generated by \(Y-r^nw\), because \(r(Y-r^nw)=-Y(uw-r)+w(uY-r^{n+1})\).
  - After completion, the chart ring is \(A\langle x,y\rangle/(xy-r)\), a **fine chart**, with \(u=x\), \(Y=r^ny\).
- **\(r\)-chart** \(D_+(r)\). Write \(u'=u/r\). Here the torsion is generated by \(u'Y-r^n\), because
  \(r(u'Y-r^n)=Y(ru'-u)+(uY-r^{n+1})\).
  - Lean (`rChartToCoarse_*`): \(A[u,Y,u']/(uY-r^{n+1},ru'-u)\to A[x,y]/(xy-r^n)\), \(u\mapsto rx\), \(Y\mapsto y\),
    \(u'\mapsto x\), is onto, with kernel exactly the \(r\)-torsion.
  - After completion, the chart ring is \(C_{n-1}=A\langle u',Y\rangle/(u'Y-r^n)\), with exponent lowered by one.
- **Gluing of the two charts.** They are glued along \(D(w)=D(u')\) by \(u'=w^{-1}\), \(Y=r^nw\). This is precisely the
  fine-chain rule \(x_{\rm next}=y^{-1}\), \(y_{\rm next}=r\,y\). The blow-up is an isomorphism over \(D(u)\), where
  \((u,r)=(1)\).
- **Exactly where (H3) enters, and what changes when \(r\) is not a uniformizer.** Only (H3) is used. It makes the
  target \(A[x,y]/(xy-c)\) \(r\)-torsion-free (Lean: `nodeChart_mul_eq_zero`), so the explicit torsion relation is
  **all** of the torsion. No valuation, uniformizer, normality or domain property is used. If \(r\) were a zero divisor,
  the naive chart would have extra torsion and the identification would fail.

**The sequence (derivation).** Start with \(P_0=V=\mathrm{Spf}\,C_{e-1}\), with \(u_0=X\). For \(m=1,\dots,e-1\), let
\[P_m=\mathrm{Bl}_{(X,\,r^m)\mathcal O_{P_{m-1}}}(P_{m-1}).\]
Inductively, \(P_{m-1}\) is covered by fine charts \(U'_0,\dots,U'_{m-2}\) and one remainder chart
\(Q_{m-1}=A\langle u_{m-1},Y\rangle/(u_{m-1}Y-r^{e-m+1})\), where \(u_{m-1}=X/r^{m-1}\).

- On the fine chart \(U'_j\) (\(j\le m-2\)), \(X=r^jx_j\) and \(r^m=r^jx_j\cdot x_j^{m-j-1}y_j^{m-j}\). So
  \((X,r^m)=(r^jx_j)\) is invertible, since \(x_j\) and \(r\) are nonzerodivisors, and nothing happens there.
- On \(Q_{m-1}\), \((X,r^m)=r^{m-1}(u_{m-1},r)\). Blowing up an ideal times a nonzerodivisor is the same as blowing up the
  ideal, so this is the basic step with \(n=e-m\ge1\). It produces:
  - the fine chart \(U'_{m-1}=A\langle x_{m-1},y_{m-1}\rangle/(x_{m-1}y_{m-1}-r)\), with
    \(x_{m-1}=u_{m-1}=X/r^{m-1}\) and \(Y=r^{e-m}y_{m-1}\);
  - the new remainder \(Q_m\), with \(u_m=X/r^m\).
- The new overlaps follow the fine rule. The old overlap \(U'_{m-2}\cap Q_{m-1}=D(u_{m-1})\) lies in \(U'_{m-1}\), and
  \(U'_{m-2}\cap Q_m=D(ru_m)=\emptyset\).
- After \(m=e-1\), \(Q_{e-1}=A\langle u_{e-1},Y\rangle/(u_{e-1}Y-r)\) is the fine chart \(j=e-1\), with
  \(x_{e-1}=X/r^{e-1}\) and \(y_{e-1}=Y\).

**Comparison with \(W_k\) (derivation).** \(P_{e-1}\) is covered by \(e\) fine charts \(j=0,\dots,e-1\), glued by the fine
rule. The structure map sends \(X\mapsto r^jx_j\) and \(Y\mapsto r^{e-1-j}y_j\). These are exactly \(\varphi_{ek+j}\) and
the gluing of \(W_k\). Hence
\[ f|_{W_k}:W_k\;\cong\;P_{e-1}\longrightarrow V_k,\qquad\text{a composite of }e-1\text{ admissible formal blow-ups}.\]

### 3.2 One global admissible ideal (derivation)

> **Superseded.** The argument below cites the product rule for blow-ups. A proof that avoids it, by universal
> properties and a checked local lemma, is in `GateA_FormalGeometrySharpening.md` §4.

Define a coherent open ideal \(\mathcal I\subset\mathcal O_{F_{r^e}}\) by
\[\mathcal I|_{V_k}=\prod_{m=1}^{e-1}(X_k,r^m)\,(Y_k,r^{e-m}).\]
- It glues. On \(D(Y_k)\), \((X_k,r^m)=(r^eY_k^{-1},r^m)=(r^m)\) and \((Y_k,r^{e-m})=(1)\). On \(D(X_{k+1})\),
  \((X_{k+1},r^m)=(1)\) and \((Y_{k+1},r^{e-m})=(r^{e-m})\). Both sides give \((r^{e(e-1)/2})\).
- It is open: it contains \(r^{e(e-1)}\).
- On \(W_k\), every \((Y_k,r^{e-m})\mathcal O\) is already invertible. On chart \(j\) it is \((r^{e-m})\) if \(j\le m-1\),
  and \((r^{e-1-j}y_j)\) if \(j\ge m\). Combining the product rule \(\mathrm{Bl}_{IJ}=\mathrm{Bl}_{J\mathcal O}\circ\mathrm{Bl}_I\)
  with the triviality of blowing up an invertible ideal, and with §3.1, gives
\[ f\;\cong\;\mathrm{Bl}_{\mathcal I}(F_{r^e})\longrightarrow F_{r^e}\quad\text{globally}. \]

### 3.3 Properness and admissibility (derivation)

- Formal blow-ups of coherent open ideals on noetherian formal schemes are proper, indeed projective. Properness is
  local on the target. So \(f\) is **proper**, adic and quasi-compact (\(f^{-1}(V_k)=W_k\) is quasi-compact).
- Equivalently, by the EGA III criterion (an adic morphism of locally noetherian formal schemes is proper iff its
  reduction modulo an ideal of definition is proper), it suffices that \(f_0:W_{k,0}\to V_{k,0}\) is proper. That
  holds because \(f_0\) is the reduction of the projective morphism of §3.1.
- \(F_r\) and \(F_{r^e}\) are admissible (§1.1), and \(f\) is an admissible blow-up. In this sense \(f\) is a **proper
  admissible formal modification**.
- \(f\) is **not** an isomorphism, because \(e\ge2\) and positive-dimensional fibres occur (§3.6).

### 3.4 Generic fibres (derivation, standard adic-space facts)

\(A[1/r]\) is a Tate ring with noetherian ring of definition \(A\). Every \(A\langle Z_1..Z_n\rangle\) is noetherian, so
\(A[1/r]\) is strongly noetherian and Huber's generic fibre functor \(\mathfrak X\mapsto\mathfrak X_\eta\) applies
(sheafiness holds).

- For an admissible blow-up \(\mathrm{Bl}_J\mathrm{Spf}\,C\to\mathrm{Spf}\,C\) with \(J=(g_1..g_s)\ni r^N\), the charts
  have generic fibres equal to the rational subsets \(R(g_1..g_s/g_l)\). These cover \(\mathrm{Spa}(C[1/r],C^+)\),
  since \(J\) generates the unit ideal of \(C[1/r]\).
- The torsion removed in §3.1 dies after inverting \(r\), so it does not affect the generic fibre.
- Hence \(f_\eta:(F_r)_\eta\to(F_{r^e})_\eta\) is an **isomorphism**.

**Explicit form.**
- \((U_i)_\eta=\{|r|^{i+1}\le|T|\le|r|^i\}\) and \((V_k)_\eta=\{|r|^{e(k+1)}\le|S|\le|r|^{ek}\}\), annuli in the analytic
  torus over \(A[1/r]\).
- Under \(\varphi_{ek+j}\), \(X_k=r^{-ek}S\) is sent to \(r^jx_{ek+j}=r^{-ek}T\). So \(f_\eta\) is \(S\mapsto T\), the
  identity of torus coordinates, and \((V_k)_\eta=\bigcup_{j=0}^{e-1}(U_{ek+j})_\eta\).
- Inside \((V_k)_\eta\), \((U_{ek+j})_\eta\) is the rational subset \(\{|X_k|\le|r|^j,\ |Y_k|\le|r|^{e-1-j}\}\).

### 3.5 \(f_*\mathcal O_{F_r}=\mathcal O_{F_{r^e}}\) and \(R^1f_*\mathcal O_{F_r}=0\) (derivation)

**Coefficient description of the charts.**
- Every element of \(O_j\) is uniquely \(\sum_{m\ge0}a_mx_j^m+\sum_{n\ge1}b_ny_j^n\) with \(a,b\to0\). Uniqueness comes from
  the injection into \(A\langle y^{\pm1}\rangle\) and (H3).
- On the overlap \(A\langle y_j^{\pm1}\rangle\) (\(=A\langle x_{j+1}^{\pm1}\rangle\)), comparing coefficients of
  \(y_j^{n}\) gives:
  - \(b^{(j)}_n=r^nb^{(j+1)}_n\) for \(n\ge1\), using \(y_{j+1}=ry_j\);
  - \(r^ma^{(j)}_m=a^{(j+1)}_m\) for \(m\ge0\), using \(x_j=ry_j^{-1}\) and \(x_{j+1}=y_j^{-1}\).

**\(H^0\).** A compatible family on \(W_k\) is determined by \(a:=a^{(0)}\) and \(b:=b^{(e-1)}\), with
\(a^{(j)}_m=r^{jm}a_m\) and \(b^{(j)}_n=r^{(e-1-j)n}b_n\). Every pair of null sequences occurs. These are exactly the
images of \(\sum a_mX^m+\sum b_nY^n\in B_k\) under the \(\varphi_{ek+j}\). So \(\Gamma(W_k,\mathcal O)=B_k\), and similarly
over \(D(X_k)\) and \(D(Y_k)\). Hence \(\mathcal O_{F_{r^e}}\to f_*\mathcal O_{F_r}\) is an isomorphism.

**\(H^1\).** The cover of \(W_k\) by \(e\) affine charts has affine consecutive overlaps and no triple overlaps, so
Čech cohomology computes coherent cohomology. Given overlap classes \(c_j=\sum\gamma^{(j)}_ny_j^n\):
- put the \(n\ge1\) part into the \(b\)-coefficients of the chart on the left;
- put the \(n\le0\) part into the \(a\)-coefficients of the chart on the right.

This works inductively along the chain, with null sequences preserved. So \(H^1(W_k,\mathcal O)=0\), i.e.
\(R^1f_*\mathcal O=0\).

**Consequences.**
- \(f\) is a contraction in the strong sense.
- \(f\) is an epimorphism among formal schemes: it is surjective, and \(f^\#\) is an isomorphism onto \(f_*\mathcal O\).
  So a morphism \(g\) out of \(F_{r^e}\) is determined by \(g\circ f\). This is used in §4.

### 3.6 Special fibres and exactly which lines are contracted (derivation)

Reduce \(\varphi_{ek+j}\) modulo \(r\):

| \(j\) | \(X_k\mapsto\) | \(Y_k\mapsto\) | effect on \(U_{ek+j,0}\) |
|---|---|---|---|
| \(0\) | \(x\) | \(0\) | \(x\)-axis (\(\subset C_{ek-1}\)) maps isomorphically onto the \(X_k\)-axis; \(y\)-axis (\(\subset C_{ek}\)) maps to \(P_k\) |
| \(1..e-2\) | \(0\) | \(0\) | all of \(U_{ek+j,0}\) maps to \(P_k\) |
| \(e-1\) | \(0\) | \(y\) | \(y\)-axis (\(\subset C_{ek+e-1}\)) maps isomorphically onto the \(Y_k\)-axis; \(x\)-axis (\(\subset C_{ek+e-2}\)) maps to \(P_k\) |

**Theorem 3.6.**
- \(f_0\) maps \(C_{ek-1}\) isomorphically onto \(D_{k-1}\) (\(Y_{k-1}\mapsto y_{ek-1}\), \(X_k\mapsto x_{ek}\)).
- \(f_0\) maps each of the **\(e-1\)** lines \(C_{ek},C_{ek+1},\dots,C_{ek+e-2}\) to the node section \(P_k\), via the
  structure map \(\mathbb P^1_{A/r}\to\mathrm{Spec}\,A/r\cong P_k\).
- The scheme-theoretic fibre is \(f_0^{-1}(P_k)=C_{ek}\cup\dots\cup C_{ek+e-2}\), a chain of \(e-1\) relative lines
  meeting at \(p_{ek+1},\dots,p_{ek+e-2}\). It contains the \(e\) fine node sections \(p_{ek},\dots,p_{ek+e-1}\), where
  \(p_{ek}\) and \(p_{ek+e-1}\) are its points of attachment to the surviving lines.
- \(f_0\) is an isomorphism over \((F_{r^e})_0\setminus\bigcup_kP_k\).
- Surviving lines are \(C_i\) with \(i\equiv-1\pmod e\). Contracted lines are \(C_i\) with \(i\not\equiv-1\pmod e\),
  exactly \(e-1\) above each coarse node.

If \(A/r\) is a field, these are irreducible components and the special fibres are reduced. In general, multiply by
the irreducible components of \(\mathrm{Spec}(A/r)\) as in §1.2: each relative line has as many irreducible components
as \(\mathrm{Spec}(A/r)\).

### 3.7 Not claimed

- Neither \(F_r\) nor \(F_{r^e}\) is claimed regular, normal or reduced.
- Over a nonregular \(A\), \(O_i\) is not regular.
- Even over a DVR, \(B_k\) is singular at \(P_k\) (type \(A_{e-1}\) when \(r\) is a uniformizer, coarser otherwise).
- "Resolution" language is therefore **not** used. \(f\) is described only as the explicit admissible blow-up above.

---

## 4. Task 3: literal shifts and descent

**Definitions.**
- \(s:U_i\xrightarrow{=}U_{i+1}\) is given on rings by \(x_{i+1}\mapsto x_i\), \(y_{i+1}\mapsto y_i\), and is the identity
  on \(A\).
- \(t:V_k\to V_{k+1}\) is defined in the same way.

They are compatible with the gluing: \(s\) maps \(D(y_i)\) to \(D(y_{i+1})\) and \(D(x_i)\) to \(D(x_{i+1})\), and the
transition formulas are index-independent. So they define automorphisms \(s\in\mathrm{Aut}_A(F_r)\) and
\(t\in\mathrm{Aut}_A(F_{r^e})\). On generic tori, \(s_\eta:T\mapsto rT\) and \(t_\eta:S\mapsto r^eS\).

**Theorem 4.1 (equivariance, derivation; chart identity).** \(f\circ s^e=t\circ f\).

*Proof.* \(s^e\) maps \(U_{ek+j}\) to \(U_{e(k+1)+j}\) with the same \(j\), by the identity on generators. Both sides on
\(U_{ek+j}\) are then \(\varphi_j\) followed by the inclusion of \(V_{k+1}\). ∎

Iterating gives \(f\circ s^{ed}=t^d\circ f\) for all \(d\in\mathbb Z\).

**Theorem 4.2 (which literal shifts descend).** For \(m\in\mathbb Z\) the following are equivalent:
1. there is a morphism \(g:F_{r^e}\to F_{r^e}\) (not assumed adic or invertible) with \(g\circ f=f\circ s^m\);
2. \(e\mid m\).

In that case \(g=t^{m/e}\), and \(g\) is unique.

*Proof (derivation; the index lemma is checked in Lean).*
- (2)⇒(1) is Theorem 4.1.
- Uniqueness follows from §3.5, since \(f\) is an epimorphism.
- (1)⇒(2). Choose a point \(\xi\in\mathrm{Spec}(A/r)\) (it exists since \(A/r\neq0\)) and let \(p_i(\xi)\) be the
  corresponding point of the node section \(p_i\).
  - By §3.6, \(f(p_i(\xi))=P_{\lfloor i/e\rfloor}(\xi)\), and these are distinct for distinct \(\lfloor i/e\rfloor\).
  - \(s^m\) maps \(p_i(\xi)\) to \(p_{i+m}(\xi)\), and \(g\circ f\) is constant on the fibre containing \(p_0(\xi)\) and
    \(p_{e-1}(\xi)\).
  - So \(\lfloor m/e\rfloor=\lfloor (e-1+m)/e\rfloor\), which forces \(e\mid m\). Lean: `nodeIndex_descends_iff`
    proves that a map \(g\) of node indices with \(\lfloor(i+m)/e\rfloor=g(\lfloor i/e\rfloor)\) exists iff \(e\mid m\),
    and `nodeIndex_descends_unique` proves that it is then \(k\mapsto k+m/e\). ∎

**Consequences.** Only \(s^{e\mathbb Z}\) descends, so \(s\) must not replace \(s^e\). No period \(e\) or \(2e\) of the
source is asserted; that would require a given period marking.

**Remark (twisted shifts).** For \(u\in A^\times\), \(s_u\) (\(x_{i+1}\mapsto ux_i\), \(y_{i+1}\mapsto u^{-1}y_i\)) is also
compatible with the gluing, and \(f\circ s_u^e=t_{u^e}\circ f\). It acts on the dual graph exactly as \(s\) does. This
is relevant to §5.4 and §6.

---

## 5. Task 4: equivariant quotient and descent under a **given** action

**Input (must be supplied, not derived).**
- An action of \(\mathbb Z\) on \(F_r\) whose generator \(\sigma\) **equals** \(s^{m}\) as an automorphism of formal
  \(A\)-schemes, with \(m=ed\) and \(d\ge1\).
- The action of \(\mathbb Z\) on \(F_{r^e}\) by \(\tau=t^d\).

For the opposite orientation (\(\sigma=s^{-ed}\)), replace \(t^d\) by \(t^{-d}\).

**Theorem 5.1 (derivation).**
1. **Source quotient.** Since \(m=ed\ge2\), \(U_i\cap\sigma^n(U_i)=U_i\cap U_{i+nm}=\emptyset\) for \(n\neq0\).
   - \(\bar X:=F_r/\sigma^{\mathbb Z}\) exists by gluing \(U_0,\dots,U_{m-1}\) cyclically. This uses the chain rule plus
     \(D(y_{m-1})\cong D(x_0)\) via \(x_0\mapsto y_{m-1}^{-1}\), \(y_0\mapsto ry_{m-1}\), transported by \(\sigma\).
   - \(\pi_X:F_r\to\bar X\) is a Zariski-locally trivial \(\mathbb Z\)-torsor.
   - \(\bar X\) is separated. For \(m=2\) the two charts meet in \(D(y_0)\sqcup D(x_0)\), and the map on rings modulo
     \(r\) is still onto (the idempotent \((1,0)\) is the image of \(x_1y_0\)).
   - \(\bar X\) is proper over \(\mathrm{Spf}\,A\), since \(\bar X_0\) is an \(m\)-gon of relative lines, which is proper.
2. **Target quotient, \(d\ge2\).** The same construction gives \(\bar Y=F_{r^e}/t^{d\mathbb Z}\), a separated proper
   \(d\)-gon.
3. **Target quotient, \(d=1\).** Here \(V_k\cap t(V_k)=V_k\cap V_{k+1}=D(Y_k)\neq\emptyset\), and in fact **every**
   Zariski neighbourhood of \(P_k\) meets its \(t\)-translate.
   - So the quotient is **not** obtained by gluing opens of \(F_{r^e}\): the one chart \(V_0\) meets itself through
     **both** boundary branches \(D(Y_0)\) and \(D(X_0)\) (\(X_0=Y_0^{-1}\) after transport by \(t\)), and \(\pi_Y\) is
     étale but not a Zariski-local isomorphism at the node.
   - Construction: \(\bar Y_2=F_{r^e}/t^{2\mathbb Z}\) is an honest 2-gon, on which \(t\) induces a free involution.
     \(\bar Y_2\) is covered by finitely many \(t\)-invariant affine opens: the complements of the invariant relatively
     ample divisors given on each line by \(Y=1\), by \(Y=-1\), and by \(Y^2+Y+1=0\). Their common zero locus would force
     \(2=3=0\), so it is empty.
   - **(Superseded by `GateA_FormalGeometrySharpening.md` §5, which proves each step and corrects the choice of
     divisors.)**
   - The free \(\mathbb Z/2\)-quotient therefore exists chartwise (Spf of invariants; SGA 1, Exp. V), level by level
     modulo \(r^n\), compatibly, giving \(\bar Y=F_{r^e}/t^{\mathbb Z}\).
   - Its special fibre is a 1-gon: one relative line with its \(0\)- and \(\infty\)-sections identified. It is separated
     and proper. At its node the two branches are the images of \(D(X_0)\) and \(D(Y_0)\).
4. **Descent of \(f\).** \(\pi_Y\circ f\) is \(\sigma\)-invariant, since \(\pi_Y f\sigma=\pi_Y\tau f=\pi_Yf\).
   - So \(f\) descends uniquely to \(\bar f:\bar X\to\bar Y\) with \(\bar f\pi_X=\pi_Yf\).
   - The square is **cartesian**: \(F_r\to F_{r^e}\times_{\bar Y}\bar X\) is a morphism of \(\mathbb Z\)-torsors over
     \(\bar X\), because the actions correspond under \(\sigma\leftrightarrow\tau\), and so it is an isomorphism.
   - Hence \(\bar f\) is proper, by étale descent of properness, or Zariski descent for \(d\ge2\).
   - \(\mathcal I\) is \(t\)-invariant (same chart formulas), so \(\bar f=\mathrm{Bl}_{\bar{\mathcal I}}(\bar Y)\).
   - \(\bar f_\eta\) is an isomorphism. Explicitly, on the generic fibre this is the identification of the quotients of
     the analytic torus by \(T\mapsto r^{ed}T\) and by \(S\mapsto (r^e)^dS\).
   - Above each of the \(d\) coarse nodes, \(\bar f\) contracts exactly \(e-1\) lines. The \(m=ed\) fine lines become
     \(d\) surviving lines.
   - For \(d=1\), the local structure over the self-glued chart is computed **upstairs**: by cartesianness,
     \(\bar X\times_{\bar Y}V_0=W_0\), and the fine boundary unit-opens \(D(x_0)\) and \(D(y_{e-1})\) of the block map
     to the two branches \(D(X_0)\) and \(D(Y_0)\), which \(\tau\) identifies.

**5.4 Why a finite cyclic quotient or a graph quotient is not interchangeable with the infinite chain.**
- \(\bar X\) together with \(\pi_X\) remembers the covering only as the \(\mathbb Z\)-torsor \(\pi_X\). Recovering
  \(F_r\) and its sheets requires that torsor, which is extra data.
  - \(\bar X\) has other connected \(\mathbb Z\)- and \(\mathbb Z/N\)-covers, for example the \(Nm\)-gons, with different
    sheet sets.
  - Different \(m\) give non-isomorphic quotients (\(m\) lines versus \(m'\) lines).
- The invariants differ. For the chain, \(H^1((F_r)_0,\mathcal O)=0\); for the cycle, \(H^1(\bar X_0,\mathcal O)=A/r\neq0\).
  **(Corrected, see `GateA_FormalGeometrySharpening.md` §6.)** No claim \(\mathrm{Pic}=\prod_{\mathbb Z}\mathbb Z\) is made
  over an arbitrary \(A/r\): line bundles pulled back from \(\mathrm{Spec}(A/r)\) need not be trivial, and the earlier
  multidegree computation was done over a field. This is not used anywhere for properness.
  Statements proved on one object do not transfer to the other.
- A quotient of the **dual graph** \(\mathbb Z\to\mathbb Z/m\) does not determine a formal quotient.
  - **(Corrected, see `GateA_FormalGeometrySharpening.md` §6.)** The one-step \(s_u\) has generic multiplier \(ur\),
    so the iterate \(s_u^m\) has multiplier \(u^mr^m\) and quotient generic fibre \(\mathbb G_m^{an}/(u^mr^m)^{\mathbb Z}\).
    The differently twisted \(m\)-step map \(s_{u,m}:=\lambda_u\circ s^m\) (\(\lambda_u:x\mapsto ux,\ y\mapsto u^{-1}y\)) has
    multiplier \(ur^m\). Both have the same graph action as \(s^m\), and their quotients are in general not isomorphic
    to \(\mathbb G_m^{an}/(r^m)^{\mathbb Z}\).
  - So the formal action, not merely its graph shadow, must be given.
- A finite cyclic quotient of the sheet set (\(\mathbb Z/N\)) is a further, different object. Nothing here relates it
  to the infinite covering without an explicit comparison map.

---

## 6. Task 5: data needed to compare with a separately prescribed model and marked fibre

An isomorphism of generic fibres or function fields does not determine the formal model. Example: \(f\) itself is the
identity on generic tori (\(S\mapsto T\)), yet \(f\) is not an isomorphism (§3.6). Agreement at one scalar point is even
weaker. To identify a prescribed object \((\mathfrak M,\dots)\) with \((F_r,\dots)\) or \((F_{r^e},\dots)\), the following
are **indispensable**:

1. **A model isomorphism.** An isomorphism of formal \(A\)-schemes \(\Phi:\mathfrak M\xrightarrow{\sim}F_r\) (and/or
   \(\mathfrak M'\cong F_{r^e}\)), compatible with the given structure maps. Recording the generic fibre map
   \(\Phi_\eta\) alone is not enough. \(\Phi\) must also fix the **indexing convention** (§7) and an origin.
2. **Line or frame data.** The prescribed invertible sheaf and frame, or a marking, must be transported: an isomorphism
   \(\Phi^*\mathcal L\cong\mathcal L_{\mathfrak M}\) and the frame. On the chain, \(\mathrm{Aut}=\Gamma(\mathcal O)^\times\)
   acts, so the frame is extra data.
3. **Graph marking.** A bijection of components and nodes with \(\mathbb Z\) (origin and orientation) compatible with
   \(\Phi\). Reversing the orientation turns \(s\) into \(s^{-1}\).
4. **Deck marking.** The statement that the actual deck generator \(\sigma_{\mathfrak M}\) corresponds under \(\Phi\) to
   \(s^{\pm ed}\) **exactly**. That excludes a twist \(s_u\), a different exponent, or an action defined only on the
   graph. The target generator must correspondingly be \(t^{\pm d}\) under \(\Phi'\).
5. **All covering sheets.** An identification of the full fibre of the covering, as a \(\mathbb Z\)-torsor or as the
   prescribed marked fibre, with \(\{U_i\}_{i\in\mathbb Z}\), not merely one sheet or one chart containing a given point.
6. **Compatibility of \(f\) with the prescribed coarse model.** The prescribed coarse object must be identified with
   \(F_{r^e}\) (parameter \(r^e\), not \(r\)), and the prescribed contraction map with \(f\). This is a square that
   commutes on formal models, not only on generic fibres.

---

## 7. The original application boundary

**Convention transport.** The implementation uses \(x^{\rm imp}_{n+1}=r\,x^{\rm imp}_n\). Set \(i=-n\), i.e.
\(x_i:=x^{\rm imp}_{-i}\) and \(y_i:=y^{\rm imp}_{-i}\). Then \(x_{i+1}=x_i/r\), and our overlap rule becomes:
- \(D(x^{\rm imp}_n)\subset U^{\rm imp}_n\) is glued to \(D(y^{\rm imp}_{n+1})\subset U^{\rm imp}_{n+1}\) by
  \(x^{\rm imp}_n=(y^{\rm imp}_{n+1})^{-1}\) and \(y^{\rm imp}_n=r\,y^{\rm imp}_{n+1}\);
- similarly \(X^{\rm imp}_\kappa=(Y^{\rm imp}_{\kappa+1})^{-1}\) with parameter \(r^e\).

The transported block formulas are as follows. The fine chart \(n\) maps to the coarse chart \(\kappa=\lceil n/e\rceil\),
with \(j:=e\kappa-n\in\{0,\dots,e-1\}\):
\[X^{\rm imp}_\kappa\mapsto r^{\,e\kappa-n}\,x^{\rm imp}_n,\qquad Y^{\rm imp}_\kappa\mapsto r^{\,e-1-(e\kappa-n)}\,y^{\rm imp}_n .\]
- The block of \(\kappa\) is \(n\in\{e\kappa-e+1,\dots,e\kappa\}\).
- The cross-block overlap is between \(n=e(\kappa-1)\) and \(n+1=e\kappa-e+1\).
- In torus coordinates, \(x^{\rm imp}_n=r^nT\) and \(X^{\rm imp}_\kappa=r^{e\kappa}S\), and \(f_\eta\) is again \(S\mapsto T\).
- Our \(s\) is \(U^{\rm imp}_n\to U^{\rm imp}_{n-1}\). An implementation shift \(n\mapsto n+m\) is our \(s^{-m}\). It
  descends iff \(e\mid m\), to \(t^{-m/e}\).

These formulas must not be mixed with the other convention's overlap.

**The scalar point.**
- In the implementation, chart \(-j\) has \(x=v_j/r^j\) and \(y=r/x=r^{j+1}/v_j\). This is our chart \(i=j\), with torus
  coordinate \(T=v_j\).
- Its image lies in the coarse chart \(k=\lfloor j/e\rfloor\), with coordinates
  \[(X_k,Y_k)=\big(v_j/r^{ek},\;r^{e(k+1)}/v_j\big).\]
- These coordinates equal \((v_j,\ r^e/v_j)\) **iff \(k=0\), i.e. \(0\le j\le e-1\)**. For other \(j\), \((v_j,r^e/v_j)\)
  are the coarse coordinates of chart \(V_0\) read in the generic torus. They are not an integral point of \(V_0\).
- So the statement "the corresponding coarse point has coordinates \(v_j,r^e/v_j\)" holds integrally only for \(j\) in
  that range, or as a torus-coordinate statement. The coarse parameter is \(r^e\).

**Missing original binding (stated exactly; not supplied here).** To apply §5 to the original source, one needs the
following hypothesis (B):
- the specified all-level covering object comes with an isomorphism \(\Phi\) of formal \(A\)-schemes to \(F_r\), in the
  convention above;
- under \(\Phi\), its actual deck generator equals \(s^{\pm ed}\) for a specified \(d\ge1\), with no unit twist;
- the specified coarse object and generator correspond to \(F_{r^e}\) and \(t^{\pm d}\);
- items 2, 3 and 5 of §6 (frame, graph marking and sheets) are transported by \(\Phi\).

None of this follows from the chart equations. In particular, the source lattice is not determined to be \(e\mathbb Z\)
or \(2e\mathbb Z\). No finite monodromy, splitting, original-model equivalence or marked-fibre comparison is asserted.
Tasks 1–3 above are unconditional under (H). Task 4 is conditional on the supplied action.

---

## 8. Summary of exact statements

Under (H):
- (T1) \(f:F_r\to F_{r^e}\) exists and is unique with \(f|_{U_{ek+j}}=\varphi_{ek+j}\). Also \(f^{-1}(V_k)=W_k\), with the
  boundary unit-opens of Prop. 2.3.
- (T2) \(f\cong\mathrm{Bl}_{\mathcal I}F_{r^e}\), with \(\mathcal I\) as in §3.2. Over each \(V_k\), \(f\) is the explicit
  \((e-1)\)-step blow-up of §3.1. \(f\) is proper, adic and quasi-compact; \(f_\eta\) is an isomorphism;
  \(f_*\mathcal O=\mathcal O\) and \(R^1f_*\mathcal O=0\); and \(f_0\) contracts exactly the \(e-1\) relative lines
  \(C_{ek},\dots,C_{ek+e-2}\) to \(P_k\) and is an isomorphism elsewhere.
- (T3) \(f s^e=t f\). \(s^m\) descends along \(f\) iff \(e\mid m\), uniquely to \(t^{m/e}\).
- (T4) Given \(\sigma=s^{ed}\) and \(\tau=t^d\), the quotients exist, are separated and proper (with the \(d=1\)
  construction of Thm 5.1(3)), and \(\bar f\) is the descended proper admissible blow-up, with a cartesian square.

---

## 9. Lean kernels (`RequestProject/NodalContraction.lean`)

**File facts.**
- Namespace `GateAKernels.NodalContraction`, 516 lines.
- Imports `Mathlib` and `RequestProject.NodeChartFlatness` (the earlier kernel file, unchanged; SHA256
  `41bc2885e2968ef874de54df62f29ef9d75b6770a7b9712a85d2818b972e9193`).
- SHA256: `af0c417c43f5eb857faf82db1aadf7595a5cd0b5dd4d4b4b6fe74a0964d9af5a`.
- Lean 4.28.0 (Release), Mathlib `v4.28.0` at `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
- `lake build RequestProject.NodalContraction` succeeds with no errors or warnings.
- No `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by`.

**Axioms (`#print axioms`).** `nodeIndex_descends_unique` uses `[propext, Quot.sound]`. All others use
`[propext, Classical.choice, Quot.sound]`.

| result | content (A any commutative ring; \(r\), \(c\) nonzerodivisors where stated) |
|---|---|
| `nodeChart_mul_eq_zero` | \(r\) is a nonzerodivisor on \(A[x,y]/(xy-c)\) |
| `xChartToFine_surjective`, `xChartToFine_eq_zero_iff`, `xChartToFine_eq_zero_iff_pow` | \(A[X,Y,w]/(XY-r^{n+1},Xw-r)\to A[x,y]/(xy-r)\) (\(X\mapsto x\), \(Y\mapsto r^ny\), \(w\mapsto y\)) is onto, with kernel the \(r\)-torsion, which equals the \(r^\infty\)-torsion |
| `rChartToCoarse_surjective`, `rChartToCoarse_eq_zero_iff`, `rChartToCoarse_eq_zero_iff_pow` | \(A[X,Y,u]/(XY-r^{n+1},ru-X)\to A[x,y]/(xy-r^n)\) (\(X\mapsto rx\), \(Y\mapsto y\), \(u\mapsto x\)) is onto, with kernel the \(r\)-torsion, which equals the \(r^\infty\)-torsion |
| `blockMap` | \(A[X,Y]/(XY-r^{j+l+1})\to A[x,y]/(xy-r)\), \(X\mapsto r^jx\), \(Y\mapsto r^ly\) |
| `crossBlock_left` | `restrY ∘ blockMap j 0 = restrY` (last fine chart vs coarse \(D(Y)\)) |
| `crossBlock_right` | `restrX ∘ blockMap 0 l = restrX` (first fine chart vs coarse \(D(X)\), coarse transition coordinate) |
| `nodeIndex_descends_iff`, `nodeIndex_descends_unique` | \(\exists g,\ \lfloor (i+m)/e\rfloor=g\lfloor i/e\rfloor\ \forall i\iff e\mid m\); then \(g(k)=k+m/e\) |

**Not formalized.** Completions and completed localizations, formal schemes and their gluing, blow-ups as schemes,
properness, adic generic fibres, \(f_*\mathcal O\) and \(R^1f_*\mathcal O\), special-fibre geometry, and quotients by
\(\mathbb Z\) or \(\mathbb Z/2\). These are proved only in the text above.
