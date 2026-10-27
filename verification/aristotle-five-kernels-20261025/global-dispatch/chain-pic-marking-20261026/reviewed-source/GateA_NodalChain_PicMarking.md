# Split bi-infinite nodal formal chain: degrees, Picard groups, formal lifts and the residual marking ambiguity

**Scope.** This is a local derivation for the split bi-infinite chain only. It is not canonical
E, not an original model or marked fibre, and not SAME-E hJoint completion. Tensor gluing,
fraction-map algebraization and the source-lattice sign/component tasks are not repeated.

**Lean status.** The leaves are in `RequestProject/NodalChainKernels.lean`, namespace
`GateAKernels.NodalChain`, 345 lines, import `Mathlib`.
- SHA256: `0018ea462ef612ec7fcf54e2f5e8e860ed5c7f5b7602889b3362820e3ec26caa`.
- Built under Lean 4.28.0 with Mathlib `v4.28.0` (commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`). The build succeeded with no errors or warnings. It has **not** been checked under your local Lean/Mathlib 4.32; that check is still required.
- The file has no `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by`.
- `#print axioms`: `marking_scalar_unique`, `marking_no_unit_solution` and `marking_residual_root` use `[propext]`; `path_potential_unique` uses `[propext, Quot.sound]`; all the other exported results use `[propext, Classical.choice, Quot.sound]`.
- The Lean leaves are combinatorial Čech statements (§9). Everything else here is a written derivation that has not been formalized.

Notation: \(R\) is a complete DVR with uniformizer \(\pi\) and residue field \(k\). \(A_i=R[x_i,y_i]/(x_iy_i-\pi)\), \(\hat A_i\) is its \(\pi\)-adic completion, and \(B_i=R\langle y_i^{\pm1}\rangle\) is the \(\pi\)-adic completion of \(R[y_i^{\pm1}]\).

---

## 0. The object, and a gluing obstruction over \(R\)

* \(A_i\) is free over \(R\) with basis \(1,x_i^{n},y_i^{n}\) (\(n\ge1\)), since \(x_iy_i=\pi\). So \(A_i\), \(\hat A_i\) and every \(A_i/\pi^{r+1}\) are \(R\)-flat, and \(\pi\) is a nonzerodivisor on them.
* \(\hat A_i\{1/y_i\}=B_i\) because \(x_i=\pi y_i^{-1}\). In the same way \(\hat A_{i+1}\{1/x_{i+1}\}=R\langle x_{i+1}^{\pm1}\rangle\). The gluing is \(x_{i+1}=y_i^{-1}\), \(y_{i+1}=\pi y_i\); it respects \(x_{i+1}y_{i+1}=\pi\).
* **Triple overlaps.** In \(U_{i+1}\), the open glued to \(U_i\) is \(D(x_{i+1})\) and the open glued to \(U_{i+2}\) is \(D(y_{i+1})\). Their intersection is \(D(x_{i+1}y_{i+1})=D(\pi)\).
  - Modulo \(\pi^{r+1}\), and on \(\mathrm{Spf}\), this is **empty**. So the gluing data \(U_{i,i+1}=D(y_i)\), \(U_{i+1,i}=D(x_{i+1})\), \(U_{ij}=\emptyset\) for \(|i-j|\ge2\) satisfy the cocycle condition vacuously. They define schemes \(X_r\) (gluing \(\mathrm{Spec}\,A_i/\pi^{r+1}\)) and a formal scheme \(\mathfrak X=\varinjlim X_r\) with \(|\mathfrak X|=|X_0|\).
  - **Over \(R\) itself the same data are not a gluing datum.** The generic fibre \(D(\pi)\ne\emptyset\) would have to lie in both \(U_{i+1,i}\) and \(U_{i+1,i+2}\), while \(U_{i,i+2}=\emptyset\), so the cocycle condition fails.
  - An algebraic model must glue all generic fibres (Mumford-type), and that is not what is asked. So everything below is formal or modulo \(\pi^{r+1}\). No algebraization is used.
* **Properties of \(X_0\) and \(\mathfrak X\).** Pairwise overlaps of the cover \(\mathcal U=\{U_i\}\) are affine or empty, and there are no triple overlaps of distinct members. \(X_0\) is separated, since \(k[x_i,y_i]/(x_iy_i)\otimes k[x_{i+1},y_{i+1}]/(x_{i+1}y_{i+1})\to k[y_i^{\pm1}]\) is onto. It is locally of finite type and **not quasi-compact**. All original labels \(i\in\mathbb Z\) and all components are kept.

## 1. The components \(C_i\cong\mathbb P^1_k\) with their endpoints

\(U_{i,0}=\mathrm{Spec}\,k[x_i,y_i]/(x_iy_i)\) is the union of the \(x_i\)-axis and the \(y_i\)-axis, which meet at the node \(p_i=(0,0)\).
- The special fibre of \(D(y_i)\) is (\(y_i\)-axis)\(\setminus p_i\cong\mathrm{Spec}\,k[y_i^{\pm1}]\), since \(x_i=0\) there.
- It is identified with (\(x_{i+1}\)-axis)\(\setminus p_{i+1}\) by \(x_{i+1}=y_i^{-1}\).

Define \(C_i:=\{x_i=0\}\subset U_{i,0}\) glued with \(\{y_{i+1}=0\}\subset U_{i+1,0}\).
- The ideals agree on the overlap: both are \(0\) on \(D(y_i)_0=D(x_{i+1})_0\).
- \(C_i\) is disjoint from \(U_j\) for \(j\ne i,i+1\), and \(C_i\cap D(x_i)=\emptyset\) in \(U_i\). So \(C_i\) is closed.

Then \(C_i=\mathrm{Spec}\,k[t]\cup\mathrm{Spec}\,k[t^{-1}]\cong\mathbb P^1_k\), with
\[t=y_i \text{ on } C_i\cap U_i,\qquad t^{-1}=x_{i+1} \text{ on } C_i\cap U_{i+1}.\]
The endpoints are \(p_i=\{t=0\}\) and \(p_{i+1}=\{t=\infty\}\).

The intersections are \(C_{i}\cap C_{i+1}=\{p_{i+1}\}\) and \(C_i\cap C_j=\emptyset\) for \(|i-j|\ge2\). The dual graph \(\Gamma\) (vertices \(C_i\), edges \(p_i\) joining \(C_{i-1}\) and \(C_i\)) is the bi-infinite path, which is a locally finite tree.

## 2. Exact restriction degrees

**Convention.** A section \(s=s_ie_i=s_je_j\) satisfies \(s_i=c_{ij}s_j\). Then \(e_j=c_{ij}e_i\) and \(c_{ji}=c_{ij}^{-1}\).

On \(C_i\), \(L\) is framed by \(e_i\) near \(t=0\) and by \(e_{i+1}\) near \(t=\infty\). If \(c_{i,i+1}|_{C_i}=b\,t^{m}\) with \(b\in k^\times\) (every unit of \(k[t^{\pm1}]\) has this form), then
\[e_i = b^{-1}t^{-m}e_{i+1}=b^{-1}u^{m}e_{i+1}\quad(u=t^{-1}=x_{i+1}).\]
So the rational section \(e_i\) has divisor \(m\,[p_{i+1}]\) on \(C_i\), and
\[\boxed{\deg L|_{C_i}=m=\operatorname{ord}_{p_i}\big(c_{i,i+1}|_{C_i}\big)=-\operatorname{ord}_{p_{i+1}}\big(c_{i,i+1}|_{C_i}\big).}\]
Only \(c_{i,i+1}\) enters; \(c_{i-1,i}\) does not.

Check for \(m=1\): sections are \(f(t)e_i=g(u)e_{i+1}\) with \(f(t)=t\,g(1/t)\). So \(g=a+bu\) and \(f=at+b\), giving \(h^0=2\).

| transition \(c_{i,i+1}\) | \(\deg\) on every \(C_i\) |
|---|---|
| \(y_i\) (the given \(L\)) | \(+1\) |
| \(y_i^{-1}\) | \(-1\) |
| \(y_i^{2}\) (\(L^{\otimes2}\)) | \(+2\) |
| \(y_i^{-2}\) (\(L^{\otimes -2}\)) | \(-2\) |
| \(y_i^{n}\) (\(L^{\otimes n}\)) | \(n\) |

**Orientation warning.** Both choices flip the sign:
- writing the same unit in the other Laurent coordinate (\(c=x_{i+1}^{-1}\), with exponent \(-1\));
- using the frame convention \(e_i=c_{ij}e_j\) instead of \(s_i=c_{ij}s_j\).

So the degree attached to an original prescribed \(L_n\) is fixed only after the local worker has matched that orientation and convention. No identification is claimed before that.

## 3. \(\mathrm{Pic}(X_0)\cong\prod_{i\in\mathbb Z}\mathbb Z\): proved, with no extra hypotheses

**(a) Every line bundle on \(X_0\) is trivial on each \(U_{i,0}\).**
- \(k[x,y]/(xy)=k[x]\times_k k[y]\) is a Milnor square with surjective maps. It gives the exact sequence \(k[x]^\times\times k[y]^\times\to k^\times\to\mathrm{Pic}\to\mathrm{Pic}\,k[x]\times\mathrm{Pic}\,k[y]=0\).
- The first map \((a,b)\mapsto a/b\) is onto, so \(\mathrm{Pic}(U_{i,0})=0\).

**(b) Čech description.** Gluing of sheaves works for an arbitrary open cover, so line bundles trivial on every \(U_i\) correspond exactly to Čech 1-cochains modulo coboundaries. Because there are no triple overlaps, the cocycle condition is empty:
\[\mathrm{Pic}(X_0)=\operatorname{coker}\Big(\prod_{i}\mathcal O(U_{i,0})^\times\xrightarrow{\ \delta\ }\prod_i\mathcal O(D(y_i)_0)^\times\Big),\qquad \delta(a)_i=a_{i+1}/a_i ,\]
since changing frames \(e_i'=a_ie_i\) gives \(c'_{i,i+1}=c_{i,i+1}a_{i+1}/a_i\).
- The groups are **products**, because a 0-cochain is an arbitrary family. Direct sums never occur, and there is no convergence condition at \(\pm\infty\).
- The units are \(\mathcal O(U_{i,0})^\times=k^\times\): \(a+xp(x)+yq(y)\) is a unit iff its images in \(k[x]\) and \(k[y]\) are, iff \(p=q=0\).
- On the overlaps, \(k[y_i^{\pm1}]^\times=k^\times\times y_i^{\mathbb Z}\).

**(c) Cokernel.** \(\delta\) does not touch the exponents. On the \(k^\times\)-part, \(\delta\) is **onto** by explicit recursion along the tree: given \((b_i)\), set
\[a_0=1,\qquad a_{i+1}=b_ia_i\ (i\ge0),\qquad a_{i}=a_{i+1}/b_i\ (i<0).\]
The kernel of \(\delta\) is the constants \(k^\times\), so \(H^0(X_0,\mathcal O^\times)=k^\times\). Hence
\[\mathrm{Pic}(X_0)\xrightarrow{\ \sim\ }\prod_{i\in\mathbb Z}\mathbb Z,\qquad L\mapsto(\deg L|_{C_i})_i ,\]
and by §2 this is exactly the multidegree. Every family \((m_i)\in\prod\mathbb Z\) occurs, realized by \(c_{i,i+1}=y_i^{m_i}\). (Lean: `picModelEquiv`, `range_cechCoboundary_eq_ker_multidegree`, `ker_cechCoboundary`, `pathPotential_succ`.)

In graph terms, \(1\to H^1(\Gamma,k^\times)\to\mathrm{Pic}X_0\to\prod_v\mathrm{Pic}\,\mathbb P^1\to 0\), where \(H^1(\Gamma,A)=\operatorname{coker}(A^{V}\to A^{E})\) is formed with products. For the infinite tree, \(H^1(\Gamma,k^\times)=0\).

**Contrast with a finite cycle of length \(n\)** (labels in \(\mathbb Z/n\)). The same equation \(a_{i+1}=b_ia_i\) has a periodic solution **iff** the monodromy \(\prod_{i<n}b_i\) is \(1\) (Lean: `cycle_solvable_iff`), and every monodromy value occurs (`cycle_monodromy_surjective`). So \(\mathrm{Pic}(X_0^{\rm cyc})\cong\mathbb Z^n\times k^\times\), where the extra multiplicative parameter is \(H^1(\Gamma_{\rm cyc},k^\times)=k^\times\). This group is **not** substituted for the chain's Picard group.

## 4. \(H^0(X_0,\mathcal O)=k\) and \(H^1(X_0,\mathcal O)=0\)

The Čech complex of \(\mathcal U\) is \(\prod_i\mathcal O(U_{i,0})\to\prod_i k[y_i^{\pm1}]\to0\). With \(f_i=a_i+x_ip_i(x_i)+y_iq_i(y_i)\), the restrictions are
\[f_i|_{D(y_i)}=a_i+y_iq_i(y_i),\qquad f_{i+1}|_{D(x_{i+1})}=a_{i+1}+y_i^{-1}p_{i+1}(y_i^{-1}).\]
* **\(H^0=k\).** Comparing positive powers, negative powers and constants gives \(q_i=0\), \(p_{i+1}=0\) and \(a_{i+1}=a_i\). So \(f\) is constant (Lean: `cech_H0_const`).
* **\(H^1=0\).** Split \(g_i\in k[y_i^{\pm1}]\) as \(g_i^{+}+g_i(0)+g_i^{-}\). Put \(g_i^{-}\) into \(p_{i+1}\) and \(-g_i^{+}\) into \(q_i\), and solve \(a_{i+1}-a_i=g_i(0)\) by the additive recursion of §3(c) (Lean: `cech_H1_vanishes`).
* **Čech equals sheaf cohomology, despite non-quasi-compactness.**
  - \(H^1(U_{i,0},F)=0\) for quasi-coherent \(F\), so every \(F\)-torsor is trivial on each \(U_i\). Hence \(\check H^1(\mathcal U,F)=H^1(X_0,F)\) for an arbitrary index set.
  - All finite intersections are affine or empty, so by Leray (valid for any open cover) \(H^p(X_0,F)=\check H^p(\mathcal U,F)=0\) for \(p\ge2\).
  - No quasi-compactness is used.

Contrast: for the cycle, \(H^1(X_0^{\rm cyc},\mathcal O)=k\), coming from the constants around the loop.

## 5. Square-zero steps \(X_r\to X_{r-1}\)

There is an exact sequence \(0\to\mathcal O_{X_0}\xrightarrow{\pi^r}\mathcal O_{X_r}\to\mathcal O_{X_{r-1}}\to0\). It is exact by flatness, and \(\mathfrak a_r=\pi^r\mathcal O_{X_r}\) has square zero for \(r\ge1\). There is also \(0\to\mathfrak a_r\xrightarrow{1+(\cdot)}\mathcal O_{X_r}^\times\to\mathcal O_{X_{r-1}}^\times\to1\).

1. **\(\Gamma(X_r,\mathcal O)=R/\pi^{r+1}\).** The rows \(0\to k\xrightarrow{\pi^r}R/\pi^{r+1}\to R/\pi^r\to0\) and \(0\to H^0(\mathcal O_{X_0})\to H^0(\mathcal O_{X_r})\to H^0(\mathcal O_{X_{r-1}})\) map to each other. The left map is an isomorphism by §4, and the right map is one by induction. The five lemma gives the middle (only \(H^0(X_0)=k\) is used).
2. **\(H^1(X_r,\mathcal O)=0\)**, by induction from the long exact sequence and §4.
3. **Line bundles on \(X_r\) are trivial on \(U_{i,r}\).** On an affine scheme, \(H^1(\mathfrak a)=0\) makes \(\mathrm{Pic}(A/\pi^{r+1})\to\mathrm{Pic}(A/\pi^r)\) injective, and \(\mathrm{Pic}(A/\pi)=0\). So \(\mathrm{Pic}(X_r)\) is again a cokernel of a Čech map with no cocycle condition.
4. **\(\mathrm{Pic}X_r\to\mathrm{Pic}X_{r-1}\) is surjective.** Every overlap unit modulo \(\pi^{r}\) lifts to a unit modulo \(\pi^{r+1}\), and with no triple overlaps there is no obstruction. Equivalently, the obstruction group \(H^2(X_0,\mathcal O)\) is \(0\).
5. **\(\mathrm{Pic}X_r\to\mathrm{Pic}X_{r-1}\) is injective.** If \(c\equiv\delta(a)\bmod\pi^r\), lift \(a\) to units \(\tilde a\). Then \(c/\delta(\tilde a)=1+\pi^rg\). By §4, \(\bar g=f_{i+1}-f_i\) on the overlaps, and \(1+\pi^rg=\delta(1+\pi^rf)\) modulo \(\pi^{r+1}\).
   - Here \(H^1(X_0,\mathcal O)=0\) is **exactly** what is needed.
   - The surjectivity \(H^0(X_r,\mathcal O^\times)=(R/\pi^{r+1})^\times\twoheadrightarrow H^0(X_{r-1},\mathcal O^\times)\) makes \(H^1(\mathfrak a)=0\to\mathrm{Pic}X_r\) consistent.

So \(\mathrm{Pic}X_r\cong\mathrm{Pic}X_0\cong\prod_{\mathbb Z}\mathbb Z\) for every \(r\), compatibly.

## 6. The formal chain \(\mathfrak X\)

A formal line bundle is defined as an invertible \(\mathcal O_{\mathfrak X}\)-module.

* **\(\Gamma(\mathfrak X,\mathcal O)=\varprojlim\Gamma(X_r,\mathcal O)=\varprojlim R/\pi^{r+1}=R\).** \(\mathcal O_{\mathfrak X}=\varprojlim\mathcal O_{X_r}\), \(\Gamma\) commutes with limits, and \(R\) is complete. No Mittag-Leffler condition is needed for \(H^0\). Hence \(\Gamma(\mathfrak X,\mathcal O)^\times=R^\times\).
* **Every invertible \(\mathcal L\) is trivial on \(\mathfrak U_i=\mathrm{Spf}\,\hat A_i\).**
  - Frames of \(\mathcal L/\pi^{r+1}\) on \(U_{i,r}\) exist by §5.3, and they lift step by step. The lifts exist because the kernel is quasi-coherent on an affine scheme, and they are frames by Nakayama.
  - Their limit \(e_i\in\varprojlim\Gamma(U_{i,r},\mathcal L_r)=\Gamma(\mathfrak U_i,\mathcal L)\) is a frame: locally \(e_i=u\cdot(\text{generator})\) with \(u\) a unit modulo every \(\pi^{r+1}\), hence a unit.
  - Therefore \(\mathrm{Pic}\,\mathfrak X=\operatorname{coker}\big(\prod_i\hat A_i^\times\to\prod_iB_i^\times\big)\).
* **Surjectivity onto \(\mathrm{Pic}(X_0)\).** Every \((m_i)\) is realized by \(c_{i,i+1}=y_i^{m_i}\in B_i^\times\). In particular the explicitly constructed formal \(L\) (\(c=y_i\)) has multidegree \((1)_{i\in\mathbb Z}\).
* **Injectivity.** Suppose \(\bar c=\delta(\bar a)\). Lift \(\bar a\) to \(R^\times\subset\hat A_i^\times\). Then repeat §5.5 for \(r=1,2,\dots\), producing \(a^{(r)}\in\prod_i(1+\pi^r\hat A_i)\).
  - The infinite product \(\prod_ra^{(r)}_i\) converges in each complete \(\hat A_i\) **separately**. The 0-cochains form a product over \(i\), so no uniformity in \(i\) is needed.
  - The corrected cocycle is \(\equiv1\) modulo every \(\pi^r\), hence equals \(1\), since \(B_i\) is separated.

  So
  \[\mathrm{Pic}\,\mathfrak X\xrightarrow{\ \sim\ }\mathrm{Pic}\,X_0\xrightarrow{\ \sim\ }\prod_{i\in\mathbb Z}\mathbb Z\quad\text{(multidegree)},\qquad \mathrm{Pic}\,\mathfrak X\cong\varprojlim_r\mathrm{Pic}\,X_r .\]
  The last isomorphism has no \(\varprojlim^1\) term, because \(\varprojlim^1(R/\pi^{r+1})^\times=0\) (the transition maps are surjective).
* **What was needed, and the obstructions where it fails.**
  - (i) Completeness of \(R\) and of each \(\hat A_i\), and separatedness of \(B_i\).
  - (ii) \(H^1(X_0,\mathcal O)=0\), which is what gives injectivity.
  - (iii) No triple overlaps, or \(H^2=0\), which is what gives surjectivity.
  - Neither formal GAGA, nor projectivity, nor noetherian quasi-compactness of \(\mathfrak X\) is used.
  - For the finite cycle, (ii) fails. Each step then has kernel \(\cong k\) in \(\mathrm{Pic}\), injected from \(H^1(X_0,\mathcal O)\) because the units surject. So the multidegree is not injective on the formal cycle.
  - If a "formal line" meant only a compatible family of isomorphism *classes* in \(\varprojlim\mathrm{Pic}X_r\), the vanishing of \(\varprojlim^1\) above shows this gives the same group here. Over a non-surjective unit system it would not.
* The formal \(H^1(\mathfrak X,\mathcal O)\) also vanishes in the Čech sense, by the same additive successive approximation. Identifying it with sheaf cohomology on \(\mathrm{Spf}\) would need the standard vanishing of \(H^1\) on formal affines. That identification is not used above.

## 7. What this gives, and does NOT give, for a prescribed line with a fixed power marking

* A matching multidegree \(\mathrm{mdeg}(L_n^{\otimes n})=\mathrm{mdeg}(L_1)\) gives only that an isomorphism \(L_n^{\otimes n}\cong L_1\) on \(\mathfrak X\) **exists**. It fixes an isomorphism class, not a chosen isomorphism and not a section.
* **The set of isomorphisms \(\mathrm{Isom}(L_n^{\otimes n},L_1)\) is an \(R^\times\)-torsor**, because \(\mathrm{Aut}(\mathcal L)=\Gamma(\mathfrak X,\mathcal O)^\times=R^\times\). It has no preferred point. Fixing exact cocycles (\((c^{(n)})^n=c^{(1)}\) on the nose) and frames gives a specific isomorphism \(e^{(n)\otimes n}_i\mapsto e^{(1)}_i\). Frames with the same exact cocycle differ by \(\ker\delta=R^\times\), so the ambiguity is again \(R^\times\).
* **A marked section fixes the scalar.** \(\Gamma(\mathfrak X,L)\subset\prod_i\hat A_ie_i\) is \(R\)-torsion-free, so a nonzero \(\sigma_1\) has zero annihilator.
  - Given \(\sigma_n\in\Gamma(L_n)\) and nonzero \(\sigma_1\in\Gamma(L_1)\), there is **at most one** \(\varphi\) with \(\varphi(\sigma_n^{\otimes n})=\sigma_1\) (Lean: `marking_scalar_unique`).
  - Such a \(\varphi\) **exists iff** \(\varphi_0(\sigma_n^{\otimes n})\in R^\times\sigma_1\) for one (hence every) \(\varphi_0\). This is not automatic: if \(\varphi_0(\sigma_n^{\otimes n})=\pi\sigma_1\), no unit rescaling works (Lean: `marking_no_unit_solution`).
* **The \(n\)-th-root ambiguity.** Suppose \(\varphi\) and \(\sigma_1\) are fixed but \(\sigma_n\) is known only up to \(R^\times\). Then \(\nu\sigma_n\) satisfies the marking iff \(\nu^n=1\), i.e. \(\nu\in\mu_n(R)\) (Lean: `marking_residual_root`). This residual \(\mu_n(R)\) cannot be removed without further data, and no root is chosen.
  - If \(\mathrm{char}\,k\nmid n\), Hensel gives \(\mu_n(R)\cong\mu_n(k)\).
  - In mixed characteristic with \(p\mid n\), \(\mu_{p}(R)\) may be nontrivial (for example over \(\mathbb Z_p[\zeta_p]\)).
  - If \(\mathrm{char}\,R=p\), \(\mu_p(R)=1\).
* **Equivariance.** \(\mathrm{Aut}(L_n)=R^\times\) acts on pairs \((\varphi,\sigma_n)\) by \(\nu\cdot(\varphi,\sigma_n)=(\varphi\circ\nu^{-n},\nu\sigma_n)\), and this action is free. So a marked pair is unique up to unique isomorphism of \(L_n\). No constant normalization is introduced.

## 8. Coherent finite DVR base changes

Let \(R\to R'\) be a finite extension of complete DVRs, with \(\pi=u\pi'^e\) and residue field \(k'\).
- \(\mathfrak X_{R'}\) has charts \(\hat A_i\otimes_RR'=R'\langle x,y\rangle/(xy-u\pi'^e)\). These are flat, with the same special-fibre chain over \(k'\), and \(C_i\otimes k'\cong\mathbb P^1_{k'}\) is still irreducible.
- §§3–6 apply verbatim, with \(\pi'\)-adic steps and \(\pi'^r\mathcal O/\pi'^{r+1}\cong\mathcal O_{X_0'}\) by flatness. This gives \(\Gamma=R'\) (also because \(\otimes R'\) commutes with products and equalizers) and \(\mathrm{Pic}\cong\prod\mathbb Z\). Pullback preserves multidegree.
- The singularities are of type \(A_{e-1}\) when \(e>1\). This does not affect the arguments, which never use semistability over \(R'\).

**Coherence over a tower \(R\subset R'\subset R''\subset\cdots\) of finite DVR extensions.**
- When \(\sigma_n\) and \(\sigma_1\) are both fixed, the marked isomorphism is unique at each level, so the family is automatically coherent and is the base change of the one over the smallest level where it exists.
- When only the \(\mu_n\)-ambiguous data are fixed, a coherent family is a compatible system of choices in the \(\mu_n(R^{(j)})\)-torsors. This is not automatic, and it is an obligation of the local worker.
- Nothing is extended to the full infinite \(\mathcal O_J\), and no noetherianity of it is assumed.

Inherited versus tau-preserving lifts and the original cusp-root graded algebra are **not** addressed here; they remain local original obligations.

## 9. Lean leaves (`GateAKernels.NodalChain`)

| result | content |
|---|---|
| `pathPotential`, `pathPotential_succ`, `exists_path_potential`, `path_potential_unique` | explicit recursion \(a_{i+1}=b_ia_i\) on \(\mathbb Z\); solutions unique up to a constant |
| `cechCoboundary`, `multidegree`, `range_cechCoboundary_eq_ker_multidegree`, `picModelEquiv` | Čech units model: \(\prod(G\times\mathbb Z)/\delta\prod G\cong\prod_{\mathbb Z}\mathbb Z\) |
| `ker_cechCoboundary` | units \(H^0\) = constants |
| `cycle_solvable_iff`, `cycle_monodromy_surjective` | finite cycle: solvable iff monodromy \(=1\); every monodromy occurs |
| `resY`, `resX`, `cech_H1_vanishes`, `cech_H0_const` | additive Čech complex of \(\mathcal O_{X_0}\) in monomial bases: \(H^1=0\), \(H^0=k\) |
| `marking_scalar_unique`, `marking_no_unit_solution`, `marking_residual_root` | scalar fixing by a marked section, the existence obstruction, and the \(\mu_n\) residue |

**Inputs that are proved in this document, not in Lean:**
- the unit groups \(k^\times\) and \(k^\times y^{\mathbb Z}\);
- the monomial bases of the special-fibre rings and the restriction maps;
- triviality of line bundles on the charts;
- the formal successive approximation of §§5–6.

No Picard theorem is assumed as an input.
