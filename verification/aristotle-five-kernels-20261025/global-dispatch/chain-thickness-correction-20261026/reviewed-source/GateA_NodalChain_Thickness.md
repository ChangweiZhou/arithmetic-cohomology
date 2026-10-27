# Thickness follow-up: the split bi-infinite nodal formal chain with \(xy=q\), \(q=u\pi^e\), \(e\ge1\)

**Scope.** This corrects and generalizes `GateA_NodalChain_PicMarking.md` (the "previous report").
It covers only the thickness, limit and cancellation steps. It is not canonical E, an original
model or marked fibre, or SAME-E hJoint. The combinatorial Čech kernel is not repeated: it is
used unchanged, because the special fibre is unchanged (§1).

**Status.** The text is a written derivation and has **not been formalized**, except for the
bounded lemmas in `RequestProject/NodeChartFlatness.lean` (§8).
- That file is in namespace `GateAKernels.NodeThickness`, 250 lines, and imports `Mathlib`.
- SHA256: `41bc2885e2968ef874de54df62f29ef9d75b6770a7b9712a85d2818b972e9193`.
- It builds under Lean 4.28.0 with Mathlib `v4.28.0` (commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`). It has not been checked under your local 4.32.
- It has no errors, warnings, `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by`.
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for every exported result.

**Answer.** Every Pic, global-units and marking claim of the previous report survives for \(e>1\).
No claim is lost. The changes are:
- the gluing is \(y_{i+1}=q\,y_i\);
- in §8, "type \(A_{e-1}\)" becomes type \(A_{e\,e'-1}\) over \(R'\) (and already \(A_{e-1}\) over \(R\));
- the torsion-freeness behind the marking cancellation is now derived (§6), not asserted.

In particular, for this thickened chain, with no regularity, projectivity, quasi-compactness or formal GAGA:
\[\mathrm{Pic}(\mathfrak X)\xrightarrow{\ \sim\ }\prod_{i\in\mathbb Z}\mathbb Z\ \ (\text{multidegree}),\qquad\Gamma(\mathfrak X,\mathcal O)=R .\]

## Notation

- \(R\) is a complete DVR with uniformizer \(\pi\) and residue field \(k\). Also \(q=u\pi^e\) with \(u\in R^\times\) and \(e\ge1\), so \(q\neq0\) and \(q\in\pi R\). We do **not** assume \(q\) is a uniformizer.
- \(A_i=R[x_i,y_i]/(x_iy_i-q)\). \(\hat A_i\) is its \(\pi\)-adic completion. Since \(q\) and \(\pi^e\) generate the same ideal up to powers, this equals the \(q\)-adic completion, but **not** the \((\pi,x,y)\)-adic completion.
- \(B_i=R\langle y_i^{\pm1}\rangle\) is the \(\pi\)-adic completion of \(R[y_i^{\pm1}]\).
- The gluing identifies \(D(y_i)\subset\mathrm{Spf}\,\hat A_i\) with \(D(x_{i+1})\subset\mathrm{Spf}\,\hat A_{i+1}\) by \(x_{i+1}=y_i^{-1}\), \(y_{i+1}=q\,y_i\). This respects \(x_{i+1}y_{i+1}=q\), and \(\hat A_i\{1/y_i\}=B_i\) because \(x_i=q\,y_i^{-1}\).
- \(X_r\) is the gluing of the \(\mathrm{Spec}\,A_i/\pi^{r+1}\), and \(\mathfrak X=\varinjlim X_r\). The convention is \(s_i=c_{ij}s_j\), so \(c_{i,i+1}=y_i\) has degree \(+1\) on \(C_i\) (previous report §2). The original \(x/y\) names have already been swapped to match.

## 1. Gluing, triple overlaps and the special fibre

**Triple overlaps.** In \(U_{i+1}\), the open glued to \(U_i\) is \(D(x_{i+1})\) and the open glued to \(U_{i+2}\) is \(D(y_{i+1})\). They meet in \(D(x_{i+1}y_{i+1})=D(q)\).
- Since \(q\in\pi R\), \(q\) is nilpotent in \(A/\pi^{r+1}\). So \(D(q)=\emptyset\) in every \(X_r\) and in \(\mathfrak X\), and the cocycle condition is vacuous.
- Over \(R\) itself, \(D(q)\) is the nonempty generic fibre. So, as before, adjacent-only gluing over \(R\) is **invalid**. It is not used and not requested.

**Special fibre.** \(A_i/\pi=k[x,y]/(xy)\) for **every** \(e\ge1\), and the special-fibre gluing \(x_{i+1}=y_i^{-1}\), \(y_{i+1}=0\) is unchanged.
- So \(X_0\) is literally the scheme of the previous report.
- All its results carry over verbatim: the components \(C_i\cong\mathbb P^1_k\) with endpoints \(p_i,p_{i+1}\); all graph components \(i\in\mathbb Z\); the degrees; \(\mathrm{Pic}X_0\cong\prod_{\mathbb Z}\mathbb Z\); \(H^0(X_0,\mathcal O)=k\); \(H^1(X_0,\mathcal O)=0\); \(H^{\ge2}=0\); and the Lean leaves of `NodalChainKernels.lean`.

**What \(e\) does change.**
- For \(r+1\le e\), \(q\equiv0\) in \(R/\pi^{r+1}\). Then \(X_r\) is the gluing of the \((R/\pi^{r+1})[x,y]/(xy)\), a "split" thickening of \(X_0\). The smoothing \(xy=q\) first becomes visible at layer \(r=e\).
- At \(p_i\), \(xy-u\pi^e\in(\pi,x,y)^2\) when \(e>1\), so \(\hat A_i\) is **not regular** there (type \(A_{e-1}\)). Regularity is never used below.

## 2. Direct \(R\)-flatness of the possibly non-regular chart

**Lemma (embedding).** Let \(q\) be any nonzerodivisor. The map \(A=R[x,y]/(xy-q)\to R[T^{\pm1}]\), \(x\mapsto T\), \(y\mapsto qT^{-1}\), is injective. Lean: `nodeToLaurent_ker`, `nodeChart_injective`.

*Proof.*
- Modulo \(xy-q\) every polynomial is congruent to a normal form \(\sum_n f_nx^n+\sum_n g_ny^{n+1}\). This uses \(x^{a+b}y^b\equiv q^bx^a\) and \(x^ay^{a+b+1}\equiv q^ay^{b+1}\), and \((xy)^m-q^m\in(xy-q)\).
- The image of a normal form has coefficient \(f_n\) at \(T^n\) for \(n\ge0\), and \(g_nq^{n+1}\) at \(T^{-n-1}\).
- If the image vanishes, then \(f=0\), and \(g=0\) because \(q^{n+1}\) is a nonzerodivisor. ∎

**Consequences.**
- \(A\) is free on \(1,x^n,y^n\) (\(n\ge1\)).
- Over the domain \(R\), \(A\) is **torsion-free** (`nodeChart_smul_eq_zero`).
- Over the PID \(R\), \(A\) is **flat** (`nodeChart_flat`).
- \(\hat A_i\) is \(\pi\)-torsion-free, hence torsion-free over the DVR (every \(c\neq0\) is a unit times \(\pi^n\)), hence flat. Proof: if \(\pi f=0\) with \(f=(f_r)\in\varprojlim A/\pi^{r+1}\), lift \(f_r\) to \(m\in A\). Then \(\pi m=\pi^{r+1}m'\), so \(m=\pi^rm'\) by cancellation in the torsion-free \(A\). Hence \(f_{r-1}=0\) for every \(r\).
- \(B_i\) is torsion-free in the same way.
- \(\hat A_i/\pi^{r+1}=A_i/\pi^{r+1}\) is free over \(R/\pi^{r+1}\).

## 3. The square-zero layers: \(\pi^r\mathcal O_{X_r}\cong\mathcal O_{X_0}\otimes_k\pi^rR/\pi^{r+1}R\)

For \(r\ge1\), let \(\mathfrak a_r=\pi^r\mathcal O_{X_r}=\ker(\mathcal O_{X_r}\to\mathcal O_{X_{r-1}})\). Then \(\mathfrak a_r^2=0\), because \(2r\ge r+1\).

Tensoring the exact sequence \(0\to\pi^{r+1}R\to\pi^rR\to\pi^rR/\pi^{r+1}R\to0\) with the flat \(A_i\) gives a canonical isomorphism of \(A_i/\pi\)-modules
\[\pi^rA_i/\pi^{r+1}A_i\;\cong\;A_i\otimes_R\pi^rR/\pi^{r+1}R\;=\;(A_i/\pi)\otimes_k(\pi^rR/\pi^{r+1}R).\]
- Concretely, multiplication by \(\pi^r\) induces \(A_i/\pi\xrightarrow{\sim}\pi^rA_i/\pi^{r+1}A_i\). It is injective by torsion-freeness (Lean: `layer_cancel`) and surjective by definition.
- The isomorphism commutes with localization at \(y_i\) and at \(x_{i+1}\), since localization is flat. So it glues to
\[0\to\mathcal O_{X_0}\otimes_k(\pi^r/\pi^{r+1})\xrightarrow{\ \pi^r\ }\mathcal O_{X_r}\to\mathcal O_{X_{r-1}}\to0 .\]
- The line \(\pi^r/\pi^{r+1}\) is trivialized by \(\pi^r\), but the identification is canonical without that choice.
- There is also an exact sequence \(0\to\mathfrak a_r\xrightarrow{f\mapsto1+f}\mathcal O_{X_r}^\times\to\mathcal O_{X_{r-1}}^\times\to1\). It is surjective even on sections over every affine open, because lifts of units modulo a nilpotent ideal are units (Lean: `isUnit_of_map_isUnit_of_ker_le_jacobson`).

## 4. \(H^0\), \(H^1\) and Pic on each \(X_r\) (non-quasi-compact)

**Čech computation.**
- The cover \(\{U_{i,r}\}\) has affine pairwise overlaps \(U_{i,r}\cap U_{i+1,r}=D(y_i)\), empty overlaps for \(|i-j|\ge2\), and no triple overlaps.
- So, for every quasi-coherent \(F\), Leray's acyclicity theorem (valid for an arbitrary open cover, with no finiteness condition) gives \(H^p(X_r,F)\) as the cohomology of
\[\prod_iF(U_{i,r})\to\prod_iF(D(y_i))\to0\to\cdots\]
- These are products: there are no direct sums and no conditions at \(\pm\infty\). Hence \(H^{\ge2}=0\).
- \(\mathfrak a_r\) is quasi-coherent, being isomorphic to \(\mathcal O_{X_0}\).

**Induction on \(r\).** The layer sequence of §3 and \(H^0(X_0,\mathcal O)=k\), \(H^1(X_0,\mathcal O)=0\) give exact rows
\[0\to k\otimes\pi^r/\pi^{r+1}\to H^0(X_r,\mathcal O)\to H^0(X_{r-1},\mathcal O)\to H^1(X_0,\mathcal O)=0 .\]
These receive the map from \(0\to\pi^rR/\pi^{r+1}\to R/\pi^{r+1}\to R/\pi^r\to0\). The five lemma and induction give:
- \(H^0(X_r,\mathcal O)=R/\pi^{r+1}\) and \(H^1(X_r,\mathcal O)=0\);
- \(\Gamma(X_r,\mathcal O)^\times=(R/\pi^{r+1})^\times\).

**Pic of the charts.** \(\mathrm{Pic}(A_i/\pi^{r+1})=0\).
- \(\mathrm{Pic}(k[x,y]/(xy))=0\) by the Milnor square (previous report §3a).
- For a square-zero ideal on an affine scheme, the unit sequence is surjective on sections and \(H^1\) of the ideal vanishes. So \(\mathrm{Pic}\) does not change.

Hence, by gluing of sheaves along an arbitrary cover, and since there is no cocycle condition,
\[\mathrm{Pic}X_r=\operatorname{coker}\Big(\prod_i(A_i/\pi^{r+1})^\times\xrightarrow{\delta}\prod_i(B_i/\pi^{r+1})^\times\Big),\qquad\delta(a)_i=a_{i+1}/a_i .\]

**\(\mathrm{Pic}X_r\to\mathrm{Pic}X_{r-1}\) is onto.** The unit map \((B_i/\pi^{r+1})^\times\to(B_i/\pi^r)^\times\) is onto (`units_map_surjective_of_ker_le_jacobson`), and the cocycle condition is empty.

**\(\mathrm{Pic}X_r\to\mathrm{Pic}X_{r-1}\) is one-to-one.**
- Suppose \(c\equiv\delta(a)\bmod\pi^r\). Lift \(a\) to units \(\tilde a\), using surjectivity of \((A_i/\pi^{r+1})^\times\to(A_i/\pi^r)^\times\).
- Then \(c\,\delta(\tilde a)^{-1}=1+\pi^rg\). Since \(H^1(X_0,\mathcal O)=0\), \(\bar g=f_{i+1}-f_i\).
- Multiplying \(\tilde a\) by \(1+\pi^rf\) kills the cocycle. Here \((1+\pi^r\alpha)(1+\pi^r\beta)=1+\pi^r(\alpha+\beta)\) modulo \(\pi^{r+1}\).

Hence \(\mathrm{Pic}X_r\cong\mathrm{Pic}X_0\cong\prod_{\mathbb Z}\mathbb Z\) via the multidegree, compatibly in \(r\).

## 5. The fixed formal scheme \(\mathfrak X\) versus compatible systems

**(a) Global functions.** \(\mathcal O_{\mathfrak X}=\varprojlim\mathcal O_{X_r}\), and \(\Gamma\) commutes with limits, so
\[\Gamma(\mathfrak X,\mathcal O)=\varprojlim R/\pi^{r+1}=R,\qquad\Gamma(\mathfrak X,\mathcal O)^\times=R^\times .\]
No Mittag-Leffler condition is needed for \(H^0\).

**(b) Additive \(H^1\).** The Čech \(H^1(\mathfrak X,\mathcal O)=\operatorname{coker}(\prod\hat A_i\to\prod B_i)\) is \(0\).
- Solve modulo \(\pi\) using \(H^1(X_0,\mathcal O)=0\). The remainder is \(\pi g'\), and we iterate.
- \(\sum_r\pi^rf^{(r)}\) converges in each \(\hat A_i\) **separately**. No uniformity in \(i\) is needed, because 0-cochains form a product.

**(c) Line bundles on the fixed \(\mathfrak X\).** Here a line bundle means an invertible \(\mathcal O_{\mathfrak X}\)-module \(\mathcal L\). Each such \(\mathcal L\) is trivial on \(\mathfrak U_i=\mathrm{Spf}\,\hat A_i\):
- \(\mathcal L_r=\mathcal L/\pi^{r+1}\) is trivial on \(U_{i,r}\) by §4.
- Frames lift along \(\Gamma(U_{i,r},\mathcal L_r)\to\Gamma(U_{i,r-1},\mathcal L_{r-1})\). This map is onto because its kernel \(\mathcal L_0\otimes\mathfrak a_r\) is quasi-coherent on an affine scheme, and any lift of a frame is a frame because the kernel is nilpotent.
- Locally \(\mathcal L\cong\mathcal O_{\mathfrak X}\), hence \(\mathcal L=\varprojlim\mathcal L_r\). So \(e=\varprojlim e_r\) is a section, and locally \(e=v\cdot(\text{generator})\) with \(v\) a unit modulo \(\pi\). Then \(v\) is a unit on each affine formal open, by the geometric series in a \(\pi\)-adically complete ring.

Therefore
\[\mathrm{Pic}\,\mathfrak X=\operatorname{coker}\Big(\prod_i\hat A_i^\times\xrightarrow{\delta}\prod_iB_i^\times\Big).\]

**(d) \(\mathrm{Pic}\,\mathfrak X\to\mathrm{Pic}X_0\) is onto.** Take \(c_{i,i+1}=y_i^{m_i}\). The given \(L\) (\(c=y_i\)) has multidegree \((1)_i\).

**(e) \(\mathrm{Pic}\,\mathfrak X\to\mathrm{Pic}X_0\) is one-to-one.**
- Lift \(\bar a\in\prod k^\times\) to \(\prod R^\times\). Then correct by \(a^{(r)}\in\prod_i(1+\pi^r\hat A_i)\) as in §4, lifting \(f_i\) from \(A_i/\pi\) to \(\hat A_i\).
- \(\prod_ra^{(r)}_i\) converges in each complete \(\hat A_i\), and \(\delta\) is continuous coordinatewise.
- The corrected cocycle is \(\equiv1\) modulo every \(\pi^r\). It therefore equals \(1\), because \(\bigcap_r\pi^rB_i=0\).

Hence \(\mathrm{Pic}\,\mathfrak X\cong\prod_{\mathbb Z}\mathbb Z\).

**(f) Compatible systems (local effectiveness).** A compatible system means line bundles \(L_r\) on \(X_r\) together with isomorphisms \(\varphi_r:L_r|_{X_{r-1}}\cong L_{r-1}\). Such a system **is** a line bundle \(\varprojlim L_r\) on the fixed \(\mathfrak X\):
- On \(U_i\), choose frames \(e_r\) inductively. \(\varphi_r(e_r|)\) differs from \(e_{r-1}\) by a unit of \(A_i/\pi^r\). Lift that unit to \((A_i/\pi^{r+1})^\times\) (explicit surjectivity, §3) and rescale \(e_r\).
- Then \(\varprojlim L_r|_{\mathfrak U_i}\cong\varprojlim\mathcal O_{U_{i,r}}=\mathcal O_{\mathfrak U_i}\).

A merely compatible family of *isomorphism classes* \(([L_r])\in\varprojlim\mathrm{Pic}X_r\) is a different notion. The two are related by an exact sequence of pointed sets
\[1\to\varprojlim\nolimits^1_r\,\Gamma(X_r,\mathcal O)^\times\to\mathrm{Pic}\,\mathfrak X\to\varprojlim_r\mathrm{Pic}X_r\to1 .\]
- Different choices of \(\varphi_r\) differ by \(\alpha_r\in\mathrm{Aut}(L_{r-1})=(R/\pi^r)^\times\).
- Here \(\Gamma(X_r,\mathcal O)^\times=(R/\pi^{r+1})^\times\to(R/\pi^r)^\times\) is **onto**, so \(\varprojlim^1=0\). Explicitly, \(\beta_0=1\), and \(\beta_r\) is any lift of \(\alpha_r^{-1}\beta_{r-1}\). This makes \(\alpha\) a coboundary.
- So \(\mathrm{Pic}\,\mathfrak X\cong\varprojlim\mathrm{Pic}X_r\) for this chain. Over a unit system with non-surjective transitions (not the case here), the classes alone would not determine the formal line.

**(g) Where it would fail.**
- For a finite cycle, \(H^1(X_0,\mathcal O)=k\) and injectivity fails (previous report).
- Over \(R\) itself there is no gluing (§1).
- Neither failure applies to the chain.

## 6. Marking: cancellation derived from flatness

\(\mathrm{Isom}(L_n^{\otimes n},L_1)\), when it is nonempty, is an \(\mathrm{Aut}(L_1)=\Gamma(\mathfrak X,\mathcal O)^\times=R^\times\)-torsor, by §5(a).

**Torsion-freeness of the global sections.**
- By the sheaf axiom and the frames of §5(c), \(\Gamma(\mathfrak X,L)\hookrightarrow\prod_i\Gamma(\mathfrak U_i,L)\cong\prod_i\hat A_i\) as \(R\)-modules.
- Each \(\hat A_i\) is torsion-free (§2, derived from flatness of \(A_i\) via `nodeChart_smul_eq_zero` and `layer_cancel`), and products and submodules of torsion-free modules are torsion-free.
- So for \(\sigma\neq0\) and \(c\in R\), \(c\sigma=0\) implies \(c=0\). This is exactly the hypothesis `hσ` of `marking_scalar_unique`, `marking_no_unit_solution` and `marking_residual_root`, which is now **derived**, not assumed.
- It holds even though \(\mathfrak X\) is reducible, with infinitely many components, and \(\Gamma(\mathfrak X,L)\) need not be finitely generated.

**Consequences, unchanged from the previous report.**
- Given \(\sigma_n\) and \(\sigma_1\neq0\), there is at most one \(\varphi\) with \(\varphi(\sigma_n^{\otimes n})=\sigma_1\).
- Such a \(\varphi\) exists iff \(\varphi_0(\sigma_n^{\otimes n})\in R^\times\sigma_1\). If instead \(\varphi_0(\sigma_n^{\otimes n})=\pi\sigma_1\), no unit adjustment works.
- If \(\sigma_n\) is fixed only up to \(R^\times\), the residual ambiguity is \(\mu_n(R)\).
- The paper's allowed fixed power-isomorphism and unit adjustment are retained. No roots and no constant normalizations are chosen.

## 7. Finite DVR base change

Let \(R\to R'\) be finite, with \(\pi=u'\pi'^{e'}\). Then:
- \(\hat A_i\otimes_RR'=R'\langle x,y\rangle/(xy-q)\). This is already complete, because \(R'\) is finite free over \(R\).
- \(v_{\pi'}(q)=ee'\), so the singularities have type \(A_{ee'-1}\). (The previous report's "\(A_{e-1}\)" assumed \(q=\pi\).)
- §§1–6 hold verbatim with \(\pi'\)-layers, giving \(\Gamma=R'\), \(\mathrm{Pic}\cong\prod\mathbb Z\) and pullback preserving multidegree.
- Uniqueness of the marking makes it coherent along towers. With only \(\mu_n\)-ambiguous data, compatible choices remain an obligation.
- Nothing is inferred about the full infinite \(\mathcal O_J\) or about an identified source normalization or model.

## 8. Lean leaves (`RequestProject/NodeChartFlatness.lean`)

| result | content |
|---|---|
| `nodeToLaurent_ker` | for a nonzerodivisor \(q\), \(\ker(R[x,y]\to R[T^{\pm1}],\ x\mapsto T,\ y\mapsto qT^{-1})=(xy-q)\) |
| `nodeChart_injective` | \(R[x,y]/(xy-q)\hookrightarrow R[T^{\pm1}]\) |
| `nodeChart_smul_eq_zero` | over a domain with \(q\ne0\), \(R[x,y]/(xy-q)\) is torsion-free |
| `nodeChart_flat` | over a PID (e.g. a DVR) with \(q\neq0\), \(R[x,y]/(xy-q)\) is \(R\)-flat |
| `layer_cancel` | torsion-free: \(\pi^rm=\pi^{r+1}m'\Rightarrow m=\pi m'\), giving layer injectivity |
| `isUnit_of_map_isUnit_of_ker_le_jacobson`, `units_map_surjective_of_ker_le_jacobson` | unit groups surject along maps with kernel in the Jacobson radical (\(R/\pi^{r+1}\to R/\pi^r\), \(A/\pi^{r+1}\to A/\pi^r\)) |

**Not formalized:** completions, sheaf cohomology and Leray, invertible modules on formal schemes, and the limit arguments of §5. These are proved only in the text above. No Picard theorem is used as a hypothesis.
