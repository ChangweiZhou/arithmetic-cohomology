# Part 2 — formal-pic-marking: the complete-DVR infinite formal chain (Γ, Pic, effectivity, the quadratic divisor, fibre frames, the power-marking obstruction)

**Scope.** This part covers the formal scheme \(C\) exactly as specified.
* Base: \(q=u\pi^m\) with \(u\in R^\*\) and \(m\ge1\); \(q\) is **not** replaced by a uniformizer.
* Gluing: formal \(D(x_i)\) is glued to formal \(D(y_{i+1})\) by \(y_{i+1}=x_i^{-1}\). Hence \(x_{i+1}=qx_i\) and \(y_i=qy_{i+1}\).
* Frames: \(e_{i+1}=x_ie_i\).

It proves no tempered-cover identification and no arithmetic conclusion. It does not identify \(P_0\) with any analytic common-zero mark. Part 1 is independent and is reported separately in `GateA_TateDeckBinding_Report.md`. The two parts were done one after the other, not in parallel.

## 0. Versions, Lean status and boundary

* **Compiler.** Lean 4.28.0, Mathlib `v4.28.0` (commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`). This was not run under your 4.32 pin, so a re-check there is still needed.
* **Kernel file.** `RequestProject/FormalPicMarking.lean`, 525 lines, namespace `GateAKernels.FormalPicMarking`. Imports: `public import Mathlib` and `public import RequestProject.NodalChainKernels`. The second is the earlier path-potential kernel, SHA256 `0018ea462ef612ec7fcf54e2f5e8e860ed5c7f5b7602889b3362820e3ec26caa`, unchanged.
* **SHA256:** `8e435c0ac412f92c1120dca5b182ab7260f195b78cd4e93d8ba3feb1865065e2`.
* **Build.** The module builds with no errors and no warnings. It contains no `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by`.
* **`#print axioms`.** Every exported theorem uses a subset of `[propext, Classical.choice, Quot.sound]`:
  * `[propext]`: `canonicalSection_glues`, `discrepancy_rescale`, `framed_marking_exists_iff`, `no_sqrt_neg_one_Z3`;
  * `[propext, Quot.sound]`: `fEq_overlap`, `sep_of_local`, `discrepancy_class_invariant`;
  * `[propext, Classical.choice]`: `units_quotient_surjective`;
  * `[propext, Classical.choice, Quot.sound]`: all the others (`fEq_zero_at_P0`, `val_fEq`, `val_fEq_Ci`, `val_fEq_Ci_succ`, `D_dot_Ci`, `global_sections_const`, `const_compatible`, `formal_step`, `formal_coboundary`, `formal_coboundary_degree_zero`, `isUnit_of_limit`, `ml_correction`, `unique_fibre_normalized`, `no_unit_sqrt_neg_one_Z3`, and the helper lemmas).
* **Boundary.** Mathlib has no formal schemes, so the formal-geometric framework is a written proof. That covers gluing, Čech/Leray, invertible sheaves on \(\mathrm{Spf}\), and the DVR localizations at generic points of components. Every algebraic step it reduces to is a Lean theorem, marked **[L: name]**.
* **Inputs from earlier work, used and not re-proved.**
  * Node normal form and flatness: every element of \(\hat A_i=R\langle x_i,y_i\rangle/(x_iy_i-q)\) is uniquely \(\sum_{n\ge0}a_nx_i^n+\sum_{n\ge0}b_ny_i^{n+1}\) with null sequences \(a,b\). The Laurent map is injective, and \(\pi\) is a nonzerodivisor (`LaurentCompletion.laurentHat_injective`, `NodeThickness.nodeChart_flat`).
  * Finite-thickening comparison: \(\hat A_i/\pi^r\cong A_i/\pi^r\).
  * The special-fibre Čech calculation: \(H^0(C_1,O)=k\) and \(H^1(C_1,O)=0\) with Laurent splitting (`NodalChain.cech_H0_const`, `cech_H1_vanishes`). The multiplicative special-fibre result \(\mathrm{Pic}(C_1)\cong\prod_{\mathbb Z}\mathbb Z\) (`NodalChain.picModelEquiv`).
  * Those kernels were written for the mirror orientation (\(x\leftrightarrow y\)). Renaming \(x_i\leftrightarrow y_i\) turns one gluing into the other, so they apply verbatim.
  * Passing to adic completion needs only two facts: \(R\) noetherian, and \(\hat A_i\) the \(\pi\)-adic completion of the noetherian ring \(A_i\). Then \(\hat A_i\) is noetherian, \(\pi\)-adically complete, and flat over \(A_i\), and \(\hat A_i/\pi^r=A_i/\pi^r\).

## 1. The object

* **Nonadjacent and triple overlaps are empty.** Inside \(U_{i+1}\), the part glued to \(U_i\) is \(D(y_{i+1})\) and the part glued to \(U_{i+2}\) is \(D(x_{i+1})\). Their intersection is \(D(x_{i+1}y_{i+1})=D(q)\). Since \(q\in(\pi)\) is topologically nilpotent, this is empty in \(\mathrm{Spf}\) and modulo every \(\pi^r\).
  * So the cocycle condition holds vacuously. The data define schemes \(C_r=(C,O/\pi^r)\) by gluing \(\mathrm{Spec}\,A_i/\pi^r\), and \(C=\varinjlim C_r\) with \(|C|=|C_1|\).
  * The same data are **not** a gluing datum for \(\mathrm{Spec}\) over \(R\), because the generic fibre \(D(\pi)\) would have to lie in both opens. No generic-fibre gluing is used.
* **Overlap rings.** \(B_i:=O(U_i\cap U_{i+1})=\hat A_i\{x_i^{-1}\}=R\langle x_i^{\pm1}\rangle\), since \(y_i=qx_i^{-1}\) there. From the other side it is \(\hat A_{i+1}\{y_{i+1}^{-1}\}\), via \(y_{i+1}=x_i^{-1}\) and \(x_{i+1}=qx_i\).
* **Properties.** \(C_r\) is separated: the map from the tensor product of the two chart rings onto the overlap ring is surjective. It is locally noetherian and **not quasi-compact**.
* **Components.** \(C_i\) is the \(y_i\)-axis of \(U_i\) glued to the \(x_{i-1}\)-axis of \(U_{i-1}\) by \(y_i=1/x_{i-1}\). So \(C_i\cong\mathbb P^1_k\) with coordinate \(t=y_i\), and \(t^{-1}=x_{i-1}\).
  * Nodes: \(p_i=\{t=0\}\) is the node of \(U_i\), and \(p_{i-1}=\{t=\infty\}\) is the node of \(U_{i-1}\).
  * Inside \(U_i\) lie \(C_i\) (where \(x_i=0\)) and \(C_{i+1}\) (where \(y_i=0\)).
* **Local singularity.** The completed local ring at a node is \(R[[x,y]]/(xy-u\pi^m)\). For \(m\ge2\) it is an \(A_{m-1}\) singularity: normal but **not regular**. Below, "regular local equation" means a nonzerodivisor generating the ideal of \(D\) (a Cartier equation).
  * \(C_i\) itself is not Cartier when \(m\ge2\). Only \(mC_i=\mathrm{div}(x_i)\) on \(U_i\) is. The divisor \(D\) is Cartier because all its multiplicities are divisible by \(m\).

## 2. Item 1 — \(\Gamma(C,O)=R\), units \(R^\*\)

**Direct proof (uses both ends of the chain).**
* Restricting the normal form of \(F_i\in\hat A_i\) to \(B_i\) gives Laurent coefficients: \(a_n\) on \(x_i^n\) for \(n\ge0\), and \(q^{n+1}b_n\) on \(x_i^{-(n+1)}\).
* Restricting \(F_{i+1}\) gives \(q^na'_n\) and \(b'_n\).
* Laurent coefficients in \(B_i\) are unique. So compatibility on all overlaps reads \(a^{(i)}_n=q^na^{(i+1)}_n\) and \(b^{(i+1)}_n=q^{n+1}b^{(i)}_n\).
* Iterating to the right gives \(a^{(i)}_n\in\bigcap_kq^{nk}R\). Iterating to the left gives \(b^{(i)}_n\in\bigcap_kq^{(n+1)k}R\).
* \(R\) is a noetherian local ring and \(q\in\mathfrak m\), so Krull's intersection theorem gives \(\bigcap_k q^kR=0\) **[L: `sep_of_local`]**.
* Hence every family of compatible chart functions is one constant **[L: `global_sections_const`]**. Conversely, constants are compatible **[L: `const_compatible`]**. So \(\Gamma(C,O)=R\), and therefore \(\Gamma(C,O^\*)=R^\*\).

**Non-quasi-compactness is essential here.**
* Killing the \(x\)-coefficients needs charts arbitrarily far to the **right**. Killing the \(y\)-coefficients needs charts arbitrarily far to the **left**.
* On a finite union \(U_a\cup\dots\cup U_b\), the global functions are much larger: they include all of \(\hat A_b\)'s \(x\)-part.
* The Lean statement uses no nullity of the sequences, so it holds for arbitrary coefficient families.

**Compatible description by finite levels.** \(H^0(C_r,O)=R/\pi^r\) (§3, F3). \(O_C=\varprojlim O_{C_r}\) as sheaves, and \(\Gamma\) commutes with \(\varprojlim\). So \(\Gamma(C,O)=\varprojlim R/\pi^r=R\), in agreement with the direct proof.

## 3. Item 1 — finite thickenings \(C_r\) (\(r\ge1\))

**F1. Additive sequence.**
\[0\to O_{C_1}\xrightarrow{\ \cdot\pi^r\ }O_{C_{r+1}}\to O_{C_r}\to0.\]
Exactness on each affine \(U_i\) follows from flatness: \(\pi\) is a nonzerodivisor on \(\hat A_i\), so \(\pi^r\hat A_i/\pi^{r+1}\hat A_i\cong\hat A_i/\pi\).

**F2. Multiplicative sequence.**
\[1\to O_{C_1}\xrightarrow{\ a\mapsto1+\pi^ra\ }O^\*_{C_{r+1}}\to O^\*_{C_r}\to1.\]
* The first map is a homomorphism because \(\pi^{2r}\equiv0\bmod\pi^{r+1}\) for \(r\ge1\).
* The last map is surjective as a map of sheaves (even on every affine open): a lift of a unit modulo a nilpotent ideal is a unit.

**F3. Cohomology.**
* \(C_r\) is separated, and \(\mathcal U=\{U_{i,r}\}\) is an affine cover. By Leray's theorem, Čech cohomology of \(\mathcal U\) computes sheaf cohomology of quasi-coherent sheaves. Leray holds for **arbitrary**, possibly infinite, affine covers, so no quasi-compactness is needed.
* Cochains are infinite products \(\prod_{i\in\mathbb Z}\). There are no triple overlaps, so the alternating Čech complex has length one. Hence \(H^p=0\) for \(p\ge2\), for every quasi-coherent sheaf.
* At \(r=1\): \(H^0=k\) and \(H^1=0\) (earlier kernels).
* Induction with F1: the long exact sequence and the five lemma (comparing with \(0\to k\to R/\pi^{r+1}\to R/\pi^r\to0\)) give \(H^0(C_r,O)=R/\pi^r\) and \(H^1(C_r,O)=0\) for all \(r\).

**F4. \(\mathrm{Pic}(C_r)\).**
* Each \(U_{i,r}\) has trivial Picard group. A rank-one projective \(A_i/\pi^r\)-module that is free modulo \(\pi\) is free by Nakayama (nilpotent ideal), and \(\mathrm{Pic}(k[x,y]/(xy))=0\).
* So \(\mathrm{Pic}(C_r)=\check H^1(\mathcal U,O^\*)=\mathrm{coker}\big(\prod_iA_{i,r}^\*\to\prod_iB_{i,r}^\*\big)\).
* F2 and F3 give
\[H^0(O^\*_{r+1})\to H^0(O^\*_r)\to H^1(O_{C_1})=0\to\mathrm{Pic}(C_{r+1})\to\mathrm{Pic}(C_r)\to H^2(O_{C_1})=0.\]
  So \(\mathrm{Pic}(C_{r+1})\cong\mathrm{Pic}(C_r)\cong\dots\cong\mathrm{Pic}(C_1)\cong\prod_{\mathbb Z}\mathbb Z\), via the multidegree, compatibly in \(r\).
* *Lifting of classes:* lift the transition units chartwise. This is always possible, and no cocycle condition is needed because there are no triple overlaps. This is the concrete form of \(H^2(O_{C_1})=0\).
* Here \(H^0(O^\*_r)=(R/\pi^r)^\*\), and the first map is \((R/\pi^{r+1})^\*\to(R/\pi^r)^\*\). It is surjective **[L: `units_quotient_surjective`]**, but the finite-level isomorphism does not need this, because \(H^1(O_{C_1})=0\). Surjectivity is needed for the inverse limit (§4, L5).

## 4. Item 1 — the formal limit: existence, uniqueness, \(\mathrm{Pic}(C)\cong\prod_{\mathbb Z}\mathbb Z\)

**L1. Local triviality.** An invertible sheaf on \(\mathrm{Spf}\,\hat A_i\) is a finite projective rank-one \(\hat A_i\)-module \(P\). Here \(P/\pi P\) is free, and \(\pi\) lies in the Jacobson radical because \(\hat A_i\) is complete. By Nakayama, a lift of a generator generates \(P\), and \(P\) is free. This is chartwise: the quasi-compactness of \(C\) never enters. So
\[\mathrm{Pic}(C)=\Big(\prod_{i\in\mathbb Z}B_i^\*\Big)\Big/\Big(\prod_i\hat A_i^\*\Big),\qquad c_i\sim\beta_i(\Lambda_{i+1})\,c_i\,\alpha_i(\Lambda_i)^{-1},\]
where \(e_{i+1}=c_ie_i\). There is no cocycle condition, since there are no triple overlaps.

**L2. Multidegree.**
* The units of the complete ring \(B_i=R\langle x_i^{\pm1}\rangle\) are the lifts of the units \(k^\*x_i^{\mathbb Z}\) of \(k[x_i^{\pm1}]\): \(B_i^\*=R^\*\cdot x_i^{\mathbb Z}\cdot(1+\pi B_i)\). Lifting \(k^\*\) to \(R^\*\) is the level-0 case of the unit surjectivity.
* Similarly \(\hat A_i^\*=R^\*(1+\pi\hat A_i)\).
* The special fibre of \(U_i\cap U_{i+1}\) is the \(x_i\)-axis minus the node, which lies in \(C_{i+1}\). If \(\bar c_i=\bar a\,x_i^{n}\), then \(\deg(L|_{C_{i+1}})=n\) (§5 checks the sign). Changing frames does not change \(n\).

**L3. Surjectivity onto the full product.** For any \((n_i)\in\prod_{\mathbb Z}\mathbb Z\), take \(c_i=x_i^{n_{i+1}}\). Unbounded sequences and sequences with infinitely many nonzero terms are allowed: this is the **product**, not the direct sum.

**L4. Injectivity (uniqueness).**
* Multidegree \(0\) means \(c_i\equiv a_i\bmod\pi\) with \(a_i\in R^\*\).
* Then there are units \(\Lambda_i\in\hat A_i^\*\) with \(c_i\,\alpha_i(\Lambda_i)=\beta_i(\Lambda_{i+1})\) for every \(i\in\mathbb Z\) **[L: `formal_coboundary_degree_zero`]**. So the frames \(\Lambda_i^{-1}e_i\) glue to a global generator, and \(L\cong O_C\).
* Hypotheses actually used: (i) each \(\hat A_i\) is \(\pi\)-adically complete; (ii) each \(B_i\) is \(\pi\)-adically separated; (iii) the lifted form of \(H^1(C_1,O)=0\): every family \((h_i)\in\prod B_i\) is, modulo \(\pi\), of the form \(\beta_i(g_{i+1})-\alpha_i(g_i)\).
* Proof structure:
  * the constants \(a_i\) are removed by the path potential along \(\mathbb Z\);
  * then `formal_step` improves \(c\equiv1\bmod\pi^r\) to \(c\equiv1\bmod\pi^{r+1}\), using corrections \(\mu_i\equiv1\bmod\pi^r\) chosen **simultaneously for all \(i\in\mathbb Z\)** by one Čech splitting with infinite products;
  * `formal_coboundary` takes the infinite products \(\Lambda_i=\prod_r\mu^{(r)}_i\). They converge **separately in each complete chart ring \(\hat A_i\)**, and separatedness of \(B_i\) gives exact equality.
* **Why there is no \(\lim^1\) problem in the trivializations.** No limit is taken over the non-quasi-compact index set. Each chart's sequence of corrections is \(\pi\)-adically Cauchy in its own ring. The level-\((r+1)\) trivialization is built from the level-\(r\) one, so compatibility holds by construction and never has to be restored.

**L5. Effectivity and the comparison \(\mathrm{Pic}(C)\to\varprojlim\mathrm{Pic}(C_r)\).**
* *Existence (effectivity).* Take a compatible system \((L_r,\ \phi_r:L_{r+1}|_{C_r}\xrightarrow\sim L_r)\).
  * Choose frames inductively and chartwise. On the affine \(U_{i,r+1}\), \(\Gamma(U_{i,r+1},L_{r+1})\to\Gamma(U_{i,r},L_r)\) is surjective (quasi-coherent kernel on an affine). A lift of a frame is a frame (Nakayama, nilpotent).
  * The transition units \(c^{(r)}_i\in B_{i,r}^\*\) are then compatible. Their limit \(c_i\in B_i\) exists and is a unit **[L: `isUnit_of_limit`]**.
  * Gluing \(\hat A_ie_i\) along the \(c_i\) gives an invertible \(L\) on \(C\) with \(L|_{C_r}\cong L_r\) compatibly. Equivalently \(L=\varprojlim L_r\), and on \(U_i\) this is \(\varprojlim(A_i/\pi^r)e_i=\hat A_ie_i\).
  * No proper Grothendieck existence theorem is used (\(C\) is not proper or quasi-compact). Only chartwise completeness is used.
* *Uniqueness, and where \((R/\pi^{r+1})^\*\to(R/\pi^r)^\*\) is surjective.* Suppose \(L|_{C_r}\cong L'|_{C_r}\) for every \(r\), via isomorphisms \(\phi_r\) that are **not** assumed compatible.
  * The discrepancy \(\phi_r^{-1}\circ\phi_{r+1}|_{C_r}\) is an automorphism of \(L_r\), i.e. an element \(d_r\in\Gamma(C_r,O^\*)=(R/\pi^r)^\*\). This uses F3: \(H^0(C_r,O)=R/\pi^r\).
  * Because \((R/\pi^{r+1})^\*\to(R/\pi^r)^\*\) is surjective **[L: `units_quotient_surjective`]**, there are corrections \(\varepsilon_r\) with \(d_r\cdot\varepsilon_{r+1}|_{C_r}=\varepsilon_r\) **[L: `ml_correction`]**. Then \(\phi_r\circ\varepsilon_r\) is a compatible system, and its limit is an isomorphism \(L\cong L'\).
  * This is the statement \(\lim^1_r\Gamma(C_r,O^\*)=0\) (Mittag-Leffler). It is the **only** place where that surjectivity is needed.
  * Without it, the Milnor-type sequence \(1\to\lim^1\Gamma(C_r,O^\*)\to\mathrm{Pic}(C)\to\varprojlim\mathrm{Pic}(C_r)\to1\) could have a nontrivial kernel.
* **Conclusion.** \(\mathrm{Pic}(C)\xrightarrow\sim\varprojlim_r\mathrm{Pic}(C_r)\xrightarrow\sim\prod_{i\in\mathbb Z}\mathbb Z\) via component degrees. L3 and L4 give the same result directly.

## 5. Item 2 — \(\deg T|_{C_i}=+1\), the divisor \(D\), and \(O(D)\cong T^{2}\)

**Degree.** On \(C_i\): \(e_i=x_{i-1}e_{i-1}=t^{-1}e_{i-1}\). So the rational section \(e_i|_{C_i}\) is a frame on the \(t\)-chart (\(U_i\)). On the \(U_{i-1}\) side it equals \(\varpi\,e_{i-1}\), where \(\varpi=t^{-1}\) is the local coordinate at \(p_{i-1}\), so it vanishes to order one there. Hence \(\mathrm{div}(e_i|_{C_i})=[p_{i-1}]\) and \(\deg T|_{C_i}=+1\).
* Check: sections \(f(t)e_i=g(\varpi)e_{i-1}\) require \(g(\varpi)=\varpi f(1/\varpi)\). So \(\deg f\le1\) and \(h^0=2=\deg+1\).
* With \(e_{i+1}=x_i^{-1}e_i\) one would get \(-1\). The given orientation gives \(+1\). Hence \(\deg T^{2}|_{C_i}=2\).

**Local equations.** \(f_i=q^{i^2}y_i^{2i+1}\) for \(i\ge0\), and \(f_i=q^{(i+1)^2}x_i^{-2i-1}\) for \(i<0\) (`fEq`).
* *Cartier.* \(q\) is a nonzerodivisor on \(\hat A_i\) (flatness). So is \(y_i\) (and likewise \(x_i\)): in the normal form, multiplication by \(y_i\) sends \(\sum a_nx^n+\sum b_ny^{n+1}\) to \(a_0y+\sum_{n\ge1}qa_nx^{n-1}+\sum b_ny^{n+2}\), which is injective because \(q\) is a nonzerodivisor on \(R\). Hence each \(f_i\) is a nonzerodivisor of \(\hat A_i\).
* *Multiplicities.* At the generic point of \(C_i\cap U_i\), \(y_i\) is a unit. The local ring there is a DVR with uniformizer \(\pi\), because the quotient by \(\pi\) is the field \(k(y_i)\). So \(v_{C_i}(x_i)=v(q)=m\) and \(v_{C_i}(y_i)=0\); symmetrically \(v_{C_{i+1}}(x_i)=0\) and \(v_{C_{i+1}}(y_i)=m\).
  * Therefore \(v_{C_i}(f_i)=m\,i^2\) **[L: `val_fEq_Ci`]** and \(v_{C_{i+1}}(f_i)=m\,(i+1)^2\) **[L: `val_fEq_Ci_succ`]**, for all \(i\in\mathbb Z\), both signs.
  * \(\hat A_i\) is normal (completion of an excellent normal ring). So \(\mathrm{div}(f_i)=m i^2C_i+m(i+1)^2C_{i+1}=D|_{U_i}\).
* *Overlaps.* \(f_i=x_i^2f_{i+1}\) on \(U_i\cap U_{i+1}\), with \(y_i=qx_i^{-1}\), \(x_{i+1}=qx_i\) and \(y_{i+1}=x_i^{-1}\) **[L: `fEq_overlap`]**. The cases \(i\ge0\), \(i=-1\) and \(i\le-2\) are all covered.
* *The sheaf and its section.* \(O(D)\subset O_C[1/\pi]\) is generated on \(U_i\) by \(f_i^{-1}\). This lies in \(\hat A_i[1/\pi]\) because \(y_i^{-1}=x_i/q\).
  * Since \(f_{i+1}^{-1}=x_i^2f_i^{-1}\), the frames satisfy the same law as \(e_{i+1}^{2}=x_i^2e_i^{2}\). So \(f_i^{-1}\mapsto e_i^{2}\) defines \(O(D)\xrightarrow\sim T^{2}\).
  * The canonical section \(1=f_i\cdot f_i^{-1}\) goes to \(s_D=(f_ie_i^{2})_i\). These local sections glue **[L: `canonicalSection_glues`]**, and \(\mathrm{div}(s_D)=D\).
* *Consistency check.* With \(\mathbb Q\)-valued intersection numbers on the \(A_{m-1}\) chain (\(C_i^2=-2/m\), \(C_i\cdot C_{i\pm1}=1/m\)), \(D\cdot C_i=2\) **[L: `D_dot_Ci`]**.
* *Class-defined line.* By the Pic theorem, any class-defined line of constant degree two is isomorphic to \(T^{2}\cong O(D)\). The factor **two** is kept: \(O(D)\not\cong T\), because the degrees are \(2\ne1\).

## 6. Item 3 — fibre-frame normalization at \(P_0\)

* \(P_0\): \(x_0=1\), \(y_0=q\) is a continuous point \(\hat A_0\to R\) with \(x_0y_0=q\). Its reduction \((1,0)\) lies on the \(x_0\)-axis, which is in \(C_1\), at a smooth point.
* The fibre \(L(P_0)=P_0^\*L\) is free of rank one. \(e_0(P_0)\) is a basis of \(T(P_0)\), and \(e_0(P_0)^{2}\) is a basis of \(T^{2}(P_0)\).
* Let \(L,L'\) have equal multidegree, so \(L\cong L'\) (§4). Then:
  * \(\mathrm{Isom}(L,L')\) is a torsor under \(\mathrm{Aut}(L)=\Gamma(C,O^\*)=R^\*\), since \(\mathcal End(L)=O\) and \(\Gamma(C,O)=R\) (§2).
  * \(\mathrm{Isom}_R(L(P_0),L'(P_0))\) is also an \(R^\*\)-torsor.
  * Evaluation at \(P_0\) is \(R^\*\)-equivariant, because a global unit \(c\in R\) acts on the fibre by \(c\).
  * Hence for given bases \(b,b'\) there is a **unique** \(\phi:L\xrightarrow\sim L'\) with \(\phi(b)=b'\) **[L: `unique_fibre_normalized`]**.
* For \(O(D)\cong T^{2}\): the normalized isomorphism sends the frame \(f_0^{-1}(P_0)\) to \(e_0(P_0)^{2}\).
  * The divisor section has fibre value \(s_D(P_0)=f_0(P_0)\,e_0(P_0)^{2}=q\,e_0(P_0)^{2}\) **[L: `fEq_zero_at_P0`]**.
  * Since \(q\) is not a unit, \(s_D(P_0)\) is **not** a basis. The normalization uses the frame, never division by \(f_0(P_0)\).

## 7. Item 4 — the power-marking obstruction

**Setting.** Toric power map \(\rho:C_N\to C_M\) with \(q_M=q_N^{N/M}\), \(x_{M,i}\mapsto x_{N,i}^{N/M}\), \(y_{M,i}\mapsto y_{N,i}^{N/M}\). Then \(\rho^\*T_M\cong T_N^{\otimes N/M}\) via \(e_{M,i}\mapsto e_{N,i}^{N/M}\) (established elsewhere, used as given).
* Take a class-defined \(L\) on \(C_N\) of constant degree one. Fix an isomorphism \(\psi:L^{\otimes N}\xrightarrow\sim\rho^\*L_{\rm base}\), where \(L_{\rm base}=T_1\) on the chain with \(q_1=q_N^N\).
* Note \(\rho(P_0^{(N)})=P_0^{(1)}\), since \(x=1\) and \(y=q_N^N=q_1\).

**Discrepancy.**
* By the Pic theorem, \(L\cong T_N\). The isomorphisms \(\alpha:L\to T_N\) form an \(R^\*\)-torsor (§6).
* Each \(\alpha\) gives a framed marking \(\phi_\alpha:L^{\otimes N}\xrightarrow{\alpha^{\otimes N}}T_N^{\otimes N}\cong\rho^\*T_1\).
* Then \(\delta(\alpha):=\psi\circ\phi_\alpha^{-1}\in\mathrm{Aut}(\rho^\*T_1)=\Gamma(C_N,O^\*)=R^\*\) is an **actual global unit**, by §2 applied to \(C_N\).
* Rescaling: \(\phi_{\lambda\alpha}=\lambda^N\phi_\alpha\), so \(\delta(\lambda\alpha)=\lambda^{-N}\delta(\alpha)\) **[L: `discrepancy_rescale`]**.
* So the class \([\delta]\in R^\*/(R^\*)^N\) is independent of \(\alpha\) **[L: `discrepancy_class_invariant`]**. And \(\psi\) is a framed marking for some \(\alpha\) **iff** \(\delta(\alpha_0)\) has an \(N\)-th root in \(R^\*\) **[L: `framed_marking_exists_iff`]**.
* In fibre terms: normalize \(\alpha_0\) by a basis \(b\) of \(L(P_0)\) (§6). Then \(\delta(\alpha_0)\) is the unit with \(\psi_{P_0}(b^{\otimes N})=\delta(\alpha_0)\,e_{1,0}(P_0)\). Replacing \(b\) by \(\lambda b\) multiplies it by \(\lambda^N\).

**The required root need not lie in \(R\).** Take \(R=\mathbb Z_3\), \(q_N=3\), \(N=2\) and \(\psi:=-\phi_{\alpha_0}\). Then \(\delta=-1\), and \(-1\) is not a square in \(\mathbb Z_3\) **[L: `no_sqrt_neg_one_Z3`, `no_unit_sqrt_neg_one_Z3`]**. So this fixed power marking equals **no** framed marking, for any frame. The root exists only after the unramified extension \(\mathbb Z_3[i]\).

**Evidence still needed from the original construction.** One of:
* (E1) an original fixed fibre frame \(b\in L(P_0)\) with \(\psi_{P_0}(b^{\otimes N})=e_{\rm base}(P_0)\), i.e. the original data already supply the \(N\)-th root; or
* (E2) the root field \(R[\delta^{1/N}]\) over which the original construction is carried out, together with an account of the descent, which fails exactly when \([\delta]\ne1\).

Identifying \(P_0\) with an analytic common-zero mark is not supplied and is not assumed.

## 8. Part 2 result and remaining obligations

**Result.**
* \(\Gamma(C,O)=R\) and \(\Gamma(C,O^\*)=R^\*\). This uses both ends of the non-quasi-compact chain.
* At every finite level: the additive and multiplicative sequences, \(H^0=R/\pi^r\), \(H^1=H^2=0\), \(\mathrm{Pic}(C_r)\cong\prod_{\mathbb Z}\mathbb Z\), and lifting of classes.
* On the formal limit:
  * existence (effectivity), via chartwise frames and limits of transition units;
  * uniqueness, via chartwise-convergent coboundary corrections (Lean-checked abstract theorem), with the \(\lim^1\) step isolated as the single use of unit surjectivity;
  * \(\mathrm{Pic}(C)\cong\prod_{\mathbb Z}\mathbb Z\).
* \(\deg T|_{C_i}=+1\). \(D=\sum m i^2C_i\) is Cartier with the stated equations and \(f_i=x_i^2f_{i+1}\), and \(O(D)\cong T^{2}\) carries \(1\mapsto s_D\).
* Unique fibre-frame-normalized isomorphisms, with \(s_D(P_0)=q\,e_0(P_0)^2\) not a unit.
* The power-marking discrepancy is a global unit with class in \(R^\*/(R^\*)^N\), with an explicit obstruction over \(\mathbb Z_3\).

**Remaining obligations:**
1. The formal-scheme framework is written proof only, since Mathlib has no formal schemes. This covers gluing, Leray for \(C_r\), invertible sheaves on \(\mathrm{Spf}\) = projective modules, normality of \(\hat A_i\), and DVR localizations.
2. The original fixed-frame or root-field evidence (E1)/(E2) for any given power marking.
3. Not claimed: the identification of \(P_0\) with an analytic mark, a tempered-cover identification, or any arithmetic conclusion.
