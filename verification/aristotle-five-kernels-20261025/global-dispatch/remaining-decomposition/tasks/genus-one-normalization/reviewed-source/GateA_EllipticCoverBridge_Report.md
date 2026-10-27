# Gate A: algebraic-curve bridge from the invariant field \(F\) to a finite étale cover

**Versions.** Lean 4.28.0 (commit `7e01a1bf5c70`), Mathlib `v4.28.0` (commit `8f9d9cff6bd7…`). Not checked against your 4.32 pin.

**What is machine-checked and what is not.** Only the algebraic kernels in `RequestProject/EllipticCoverBridge.lean` (namespace `GateAKernels.EllipticCoverBridge`) are checked. The geometry is **not formalized** and is given as written proofs citing standard theorems. That covers curves, normalization of \(\mathbb P^1\), quotients, genus, Riemann–Hurwitz and étaleness. Each step below is tagged **[checked]** or **[prose]**.

---

## 0. The checked kernel

File: `RequestProject/EllipticCoverBridge.lean`. Its only import is `Mathlib`.

SHA256: `5ced4b453363dfc3935e1f8d07f4e2dcf970572463a3862033cb1f0aa1df9f6e`

Build: `lake build RequestProject.EllipticCoverBridge` reports `Build completed successfully` with no errors and no warnings. The file contains no `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by`.

`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for every one of these exports:
`fixedField_liftGroup`, `mem_fixed_liftGroup_iff`, `restrictHom_range`, `restrictHom_ker`, `fixingL_le_liftGroup`, `ramification_eq_zero`, `genus_quotient_eq_one`, `toS`, `algebraMap_toS`, `toS_algebraMap`, `toS_injective`, `toS_unique`, `markedEval_comp_algebraMap`, `markedEval_restrict_eq_residue`.

### Kernel A: the fixed field of the literal group \(H\) (Task 1, Galois part)
Hypotheses: fields \(K\subseteq L\subseteq\Omega\) with \(\Omega/K\) Galois (an infinite extension is allowed) and an **arbitrary** subgroup \(M'\le\operatorname{Aut}(L/K)\). Finiteness of \(M'\) is not used and \(M'\) need not be normal.
- `liftGroup K L Ω M'` is \(H'=\{\sigma\in\operatorname{Gal}(\Omega/K)\mid \exists\tau\in M',\ \sigma|_L=\tau\}\). Here "\(\sigma|_L=\tau\)" (`Restricts`) means \(\sigma(\iota x)=\iota(\tau x)\) for all \(x\in L\). Note that \(L/K\) need **not** be normal, so there is no global restriction map \(\operatorname{Gal}(\Omega/K)\to\operatorname{Aut}(L/K)\).
- `fixingL_le_liftGroup`: \(\operatorname{Gal}(\Omega/L)\le H'\). The kernel is kept, not quotiented away.
- `restrictHom` is the restriction homomorphism \(H'\to\operatorname{Aut}(L/K)\). By `restrictHom_range` its range is **exactly** \(M'\). This uses that every \(\tau\) extends to \(\Omega\), via `AlgEquiv.liftNormal`, which needs only normality of \(\Omega/K\). By `restrictHom_ker` its kernel is **exactly** \(\operatorname{Gal}(\Omega/L)\).
- `mem_fixed_liftGroup_iff` and `fixedField_liftGroup`: \(\Omega^{H'}=\iota(L^{M'})\). The proof uses Mathlib's infinite Galois correspondence \(\Omega^{\operatorname{Gal}(\Omega/L)}=L\) and then the extensions of the elements of \(M'\). It does not identify the fixed field of the infinite group with a finite quotient: it passes through the kernel \(\operatorname{Gal}(\Omega/L)\).

### Kernel B: the numerical Riemann–Hurwitz steps (Tasks 2 and 3)
- `ramification_eq_zero`: for any effective divisor `ram : ι →₀ ℕ` and any \(n\), if \(2\cdot1-2=n(2\cdot1-2)+\deg(\mathrm{ram})\) then \(\mathrm{ram}=0\).
- `genus_quotient_eq_one`: if \(n\ge1\) and \(2\cdot1-2=n(2g_X-2)\), then \(g_X=1\).

These are arithmetic only. Hurwitz's formula itself is cited in prose.

### Kernel C: the canonical map \(B\to S\) and the marked evaluators (Task 5)
Hypotheses: commutative rings \(R,S\) and a field \(L_s\). The data are \(R\to S\) (this is \(\beta\)) and \(S\to L_s\) with \(L_s=\operatorname{Frac}S\) and \(S\) integrally closed. The map \(R\to L_s\) equals the composite \(R\to S\to L_s\) (`IsScalarTower`; this is \(\psi|_R\)). Set \(B\) = `integralClosure R Ls`.
- `toS : B →ₐ[R] S` is a single map, defined once for all labels.
- `algebraMap_toS`: \(B\to S\to L_s\) is the inclusion \(B\subseteq L_s\).
- `toS_algebraMap`: on \(R\) the map is exactly \(\beta\).
- `toS_injective`.
- `toS_unique`: any ring map \(g:B\to S\) compatible with the inclusions into \(L_s\) equals `toS`.
- `markedEval e` is defined as \(e\circ\)`toS`, for any evaluator \(e:S\to A\).
- `markedEval_comp_algebraMap`: \((e\circ\mathrm{toS})|_R=e\circ\beta\).
- `markedEval_restrict_eq_residue`: if the local equality \(e\circ\beta=s\) is supplied as a hypothesis, then \((e\circ\mathrm{toS})|_R=s\). The equality is never assumed elsewhere.

No hypothesis says that \(S\) is integral or finite over \(R\), and \(B=S\) is not assumed.

---

## 1. \(F=L^M\) [prose, finished by Kernel A]

Notation: \(K:=k(x(G))=k(t)\) and \(k(E)=k(x,y)\), with generic point \(G=(x,y)\in E(k(E))\). Then \(K\subset k(E)\subset\Omega\) and \(L=k(x(Q),y(Q))\subset\Omega\). Let \(\varphi:k(E)\xrightarrow{\sim}L\) be the given marked equivalence, with \(x\mapsto x(Q)\) and \(y\mapsto y(Q)\).

**(a) \(\varphi\) is evaluation at \(Q\).** Since \(\varphi\) is an isomorphism, \(\operatorname{trdeg}_kL=1\). So \(Q\) lies on no proper closed subset of \(E\) defined over \(k\): \(Q\) is a generic point. In particular \(Q\ne O\), and every \(f\in k(E)\) is regular at \(Q\). The two maps \(f\mapsto f(Q)\) and \(\varphi\) are \(k\)-homomorphisms that agree on \(x\) and \(y\). Hence \(\varphi(f)=f(Q)\).

Consequently \(\varphi(f\circ[l])=f([l]Q)=f(G)\). So \(\varphi\) carries \([l]^*k(E)\) onto the subfield \(k(G)=k(E)\subset L\). In particular \(K\subset k(E)\subset L\) and \([L:k(E)]=\deg[l]=l^2\).

**(b) Translations.** For \(T\in M\subseteq E(k)[l]\), let \(\tau_T:E\to E\) be the \(k\)-automorphism \(P\mapsto P+T\) of the variety. Set \(\alpha_T:=\varphi\circ\tau_T^*\circ\varphi^{-1}\in\operatorname{Aut}(L/k)\). Then \(\alpha_T(f(Q))=f(Q+T)\); in particular \(\alpha_T(x(Q))=x(Q+T)\) and \(\alpha_T(y(Q))=y(Q+T)\).

Since \([l](P+T)=[l]P\), we have \(\alpha_T(f(G))=\varphi(f\circ[l]\circ\tau_T)=\varphi(f\circ[l])=f(G)\). So \(\alpha_T\) fixes \(k(G)\supseteq K\).

The map \(T\mapsto\alpha_T\) is a homomorphism \(M\to\operatorname{Aut}(L/K)\), because \(M\) is abelian and \((\tau_T\tau_{T'})^*=\tau_{T'}^*\tau_T^*\). It is injective: if \(\alpha_T=\mathrm{id}\) then \(Q+T=Q\), so \(T=O\). Write \(M':=\{\alpha_T\}\cong M\). Only the given \(M\) is used. There is no assumption that \(M=E[l]\), and nothing about roots of unity is used.

**(c) Extension to \(\Omega\).** \(\Omega\) is an algebraic closure of \(k(E)\), hence also of \(K\) and of \(L\). So \(\Omega/K\) is normal, and it is separable because \(\operatorname{char}k=0\). Thus \(\Omega/K\) is Galois and every \(\alpha_T\) extends to some \(\sigma\in\operatorname{Aut}(\Omega/K)\). This is `exists_extension`, via `AlgEquiv.liftNormal`.

**(d) \(H=\) `liftGroup K L Ω M'`.** \(\operatorname{Aut}(\Omega/K)\) acts on \(E(\Omega)\) coordinatewise, since \(E\) is defined over \(k\).
- Suppose \(\sigma(Q)=Q+T\) with \(T\in M\). Then \(\sigma(x(Q))=x(Q+T)=\alpha_T(x(Q))\), and similarly for \(y\). The maps \(\sigma|_L\) and \(\alpha_T\) are \(k\)-embeddings of \(L=k(x(Q),y(Q))\) that agree on generators, so \(\sigma|_L=\alpha_T\in M'\).
- Conversely, suppose \(\sigma|_L=\alpha_T\). Then \(\sigma(Q)\) and \(Q+T\) have the same affine coordinates (both are \(\ne O\)). So \(\sigma(Q)-Q=T\in M\).

A side remark: an element of \(\operatorname{Aut}(\Omega/K)\) with \(y\mapsto -y\) sends \(G\) to \(-G\). Then \([l](\sigma Q-Q)=-2G\neq0\), so it is not in \(H\). Hence \(H\subseteq\operatorname{Aut}(\Omega/k(E))\), even though \(H\) is defined over \(k(x(G))\).

**(e) Conclusion.** Kernel A, with \(K,L,\Omega,M'\) as above, gives four facts:
- \(F=\Omega^H=L^{M'}=\varphi\big(k(E)^{\tau_M^*}\big)\).
- The restriction group of \(H\) is exactly \(M'\cong M\).
- The kernel of restriction is \(\operatorname{Aut}(\Omega/L)\).
- \(K\subset k(E)\subset F\subset L\), with \([L:F]=|M|\) by Artin's theorem.

**Conjugates.** \(H\) need not be normal in \(\operatorname{Aut}(\Omega/K)\). For \(\sigma_0\in\operatorname{Aut}(\Omega/K)\) one has \(\sigma_0H\sigma_0^{-1}=\{\sigma\mid\sigma(\sigma_0Q)-\sigma_0Q\in M\}\), using that \(T\in M\) is \(k\)-rational. Its fixed field is \(\sigma_0(F)\), a \(K\)-conjugate of \(F\). These conjugates are isomorphic to \(F\) over \(K\) via \(\sigma_0\), but they are **not** identified with \(F\) as subfields of \(\Omega\). Everything below uses the literal \(F\).

**Descent over \(k\).** Nothing so far assumes \(k=\bar k\). Since \(E\) is geometrically integral, \(k\) is algebraically closed in \(k(E)\cong L\supseteq F\). Hence \(k\) is algebraically closed in \(F\).

## 2. The curve \(X\) and the étale quotient \(E\to X\) [prose, uses Kernel B]

**Construction of \(X\).** \(F/K\) is finite and separable, with \([F:K]=2l^2/|M|\). Let \(X:=\) the normalization of \(\mathbb P^1_k\) in \(F\) along \(t\mapsto x(G)\). Concretely, glue \(\operatorname{Spec}R\) and \(\operatorname{Spec}R'\), where \(R\) is the integral closure of \(k[t]\) in \(F\) (exactly the given \(R\)) and \(R'\) is the integral closure of \(k[t^{-1}]\) in \(F\).

These rings are finite over the base by the (allowed) trace-dual finiteness theorem. So \(\nu:X\to\mathbb P^1_k\) is finite. \(X\) is normal, integral and one-dimensional, hence regular. Since \(k\) is perfect, \(X\) is smooth over \(k\). It is projective (finite over \(\mathbb P^1\)) with function field \(F\).

**\(E\) as a normalization.** Via \(\varphi\), the inclusion \(K\subset L\) corresponds to the finite morphism \(x\circ[l]:E\to\mathbb P^1\). A normal projective curve that is finite over \(\mathbb P^1\) is the normalization of \(\mathbb P^1\) in its function field (Stacks Project, relative normalization). So \(E=\) the normalization of \(\mathbb P^1\) in \(L\).

**The map \(\pi:E\to X\).** The inclusion \(F\subset L\) makes the integral closures in \(F\) subrings of those in \(L\). By functoriality of relative normalization this gives a finite morphism \(\pi:E\to X\) over \(\mathbb P^1\), of degree \([L:F]=|M|\).

**\(X=E/M\).** Each \(\tau_T\), \(T\in M\), lies over \(\mathbb P^1\) because \(x\circ[l]\circ\tau_T=x\circ[l]\). It also lies over \(X\) because it fixes \(F\). Over each affine open of \(\mathbb P^1\), the preimage in \(E\) is \(M\)-stable and affine, with ring \(A_L\). The invariant ring \(A_L^M\) consists of the elements of \(L^M=F\) that are integral over the base, i.e. it is the integral closure in \(F\). Hence \(E/M\cong X\) canonically.

**Étaleness of \(\pi\).** For \(T\ne O\), \(\tau_T\) has no fixed point in \(E(\bar k)\), since \(P+T=P\Rightarrow T=O\). So every inertia group at every geometric point is trivial. Taking invariants commutes with the flat base change \(k\to\bar k\), so \((E/M)_{\bar k}=E_{\bar k}/M\). For a finite group acting with trivial inertia, the quotient map is étale (SGA 1, Exp. V; Mumford, *Abelian Varieties*, §7). So \(\pi_{\bar k}\) is étale. Étaleness descends along the faithfully flat \(k\to\bar k\), so \(\pi\) is étale over \(k\). No geometric point is assumed to be rational.

**\(X\) is geometrically connected of genus 1.** \(X\) is normal and proper, and \(k\) is algebraically closed in \(F\) (§1). So \(H^0(X,\mathcal O_X)=k\), and \(X\) is geometrically connected; it is geometrically integral since \(\operatorname{char}k=0\).

Over \(\bar k\), \(\pi\) is finite étale of degree \(n=|M|\ge1\) between smooth connected projective curves. Hurwitz's formula (Hartshorne IV.2.4) gives \(2\cdot1-2=n(2g_X-2)\), so \(g_X=1\) (`genus_quotient_eq_one`). Genus, i.e. \(\dim H^1(\mathcal O)\), is invariant under flat base change.

## 3. The morphism \(f:C\to X\) from the specific \(\psi\); étaleness [prose, uses Kernel B]

**Construction of \(f\).** Both fields have transcendence degree 1 over \(k\), so \(\psi(F)\subseteq L_s\) is algebraic and finitely generated, hence finite. It is separable since \(\operatorname{char}k=0\).

The element \(\psi(t)=\psi(x(G))\in L_s\) is transcendental over \(k\) because \(\psi\) is injective. So it defines a nonconstant, hence finite, morphism \(C\to\mathbb P^1\) (Hartshorne II.6.8). As in §2, \(C\) is the normalization of \(\mathbb P^1\) in \(L_s\) along \(\psi(t)\).

Functoriality of normalization applied to \(\psi:F\hookrightarrow L_s\) over \(K\) gives \(f:C\to X\) over \(\mathbb P^1\). This is the extension of the rational map defined by \(\psi\). It agrees with the general route: a rational map from a regular curve to a proper variety extends (valuative criterion of properness).

**Uniqueness.** Two morphisms \(C\to X\) inducing \(\psi\) agree on a dense open subset. Since \(C\) is reduced and \(X\) is separated, they are equal.

**Finiteness and degree.** \(f\) is nonconstant (dominant), hence finite and surjective, of degree \(n=[L_s:\psi(F)]\). It is separable.

**Étaleness.** Base change to \(\bar k\): \(C_{\bar k}\) and \(X_{\bar k}\) are smooth, projective and connected of genus 1. Here \(C\) is geometrically connected by hypothesis and \(X\) by §2. Hurwitz's formula for the separable map \(f_{\bar k}\) reads
\[2g_C-2=n(2g_X-2)+\deg R,\qquad R=\textstyle\sum(e_P-1)P\ \ge0\ \text{(tame, char }0).\]
With \(g_C=g_X=1\) this gives \(\deg R=0\), hence \(R=0\) (`ramification_eq_zero`). So all \(e_P=1\) and \(f_{\bar k}\) is unramified.

A finite dominant map of regular curves is flat, so \(f_{\bar k}\) is étale. Étaleness descends along \(k\to\bar k\), so \(f\) is étale. **No premise that \(f\) preserves an origin or is an isogeny is used.**

**What would change in characteristic \(p>0\).**
- *Separability is not automatic.* \(\psi(F)\subseteq L_s\) could be inseparable. For example, relative Frobenius \(E\to E^{(p)}\) has degree \(p\) between curves of genus 1 and is not étale. Hurwitz's formula needs separability.
- *Wild ramification.* For separable \(f\), \(R=\sum d_PP\) with \(d_P\ge e_P-1\), and \(d_P>0\) exactly at ramified points. So \(\deg R=0\) still forces étaleness, but the different exponents must be used in place of \(e_P-1\).
- *§1 and §2 also need changes.* \(\Omega/K\) is not separable, so \(\Omega^{\operatorname{Aut}(\Omega/L)}\) is the perfect closure of \(L\) rather than \(L\). Kernel A requires \(\Omega/K\) Galois and does not apply to \(\Omega\); it must be applied to a separable closure instead. The map \([l]\) is inseparable when \(p\mid l\). And "normal \(\Rightarrow\) smooth" for \(X\) fails over imperfect \(k\).

## 4. \(U=\operatorname{Spec}R\), \(B\), and the finite étale cover \(R\to B\) [prose]

**\(U=\operatorname{Spec}R\).** Relative normalization is affine over the base and is computed locally (Stacks Project, relative normalization). So \(\nu^{-1}(\mathbb A^1_k)\) is the spectrum of the integral closure of \(k[t]\) in \(F\), which is the literal \(R\). This gives \(U=\operatorname{Spec}R\). It is the open subset of \(X\), **not** the coordinate ring of an affine piece of \(E\).

**\(\operatorname{Spec}B=f^{-1}(U)\).** Let \(B\) be the integral closure of \(R\) in \(L_s\) via \(\psi\). Since \(R\) is integral over \(k[t]\), \(B\) is also the integral closure of \(k[t]\) in \(L_s\) (transitivity of integrality). Since \(f\) lies over \(\mathbb P^1\),
\[f^{-1}(U)=(\nu f)^{-1}(\mathbb A^1)=\operatorname{Spec}B.\]
Under this canonical identification, \(f|:f^{-1}(U)\to U\) corresponds to \(R\xrightarrow{\psi}B\).

**Finite étale of degree \([L_s:\psi(F)]\).** Base change of the finite étale \(f\) shows that \(R\to B\) is finite étale. So \(B\) is a finite projective \(R\)-module. Its rank is \(\dim_F(B\otimes_RF)=\dim_FL_s=[L_s:\psi(F)]=n\), using \(B\otimes_RF=L_s\) since \(B\) is the integral closure.

**Fibres and conjugates.** No splitting is chosen and no component is discarded.
- For any geometric point \(\bar u:\operatorname{Spec}\Omega'\to U\), the fibre \(B\otimes_R\Omega'\) is a finite étale \(\Omega'\)-algebra of dimension \(n\). It is therefore \(\cong\Omega'^n\), with exactly \(n\) geometric points, all of which are kept.
- For a closed point \(u\in U\), \(B\otimes_R\kappa(u)=\prod_{w\in f^{-1}(u)}\kappa(w)\), with each \(\kappa(w)/\kappa(u)\) finite separable and \(\sum_w[\kappa(w):\kappa(u)]=n\). The geometric points over \(u\) are the \(\kappa(u)\)-embeddings \(\kappa(w)\hookrightarrow\bar k\). These are all kept, and \(\operatorname{Gal}(\bar k/\kappa(u))\) permutes them.

## 5. The canonical map \(B\to S\) and the marked evaluators [checked: Kernel C; geometry in prose]

**The map [checked].** \(V\subseteq C\) is a normal affine open with \(S=\mathcal O(V)\) and \(\operatorname{Frac}S=L_s\) (the same \(L_s\)). The given \(\beta:R\to S\) satisfies \((S\to L_s)\circ\beta=\psi|_R\).

Each \(b\in B\) is integral over \(R\), hence over \(S\) via \(\beta\). Since \(S\) is integrally closed in \(L_s\), \(b\in S\). This gives a single map `toS`\(:B\to S\). It is an \(R\)-algebra map, so it restricts to \(\beta\) on \(R\) and is \(k\)-linear. It is injective, and it is the unique map compatible with \(L_s\). (Kernel C: `toS`, `algebraMap_toS`, `toS_algebraMap`, `toS_injective`, `toS_unique`.)

**Compatibility with \(f\) [prose].** `toS` corresponds to a morphism \(V\to\operatorname{Spec}B=f^{-1}(U)\subseteq C\). It agrees with the inclusion \(V\subseteq C\) at the generic point, since both induce \(\mathrm{id}_{L_s}\). Because \(V\) is reduced and \(C\) is separated, the two are equal.

Therefore \(V\subseteq f^{-1}(U)\), and `toS` is the restriction \(\mathcal O(f^{-1}(U))\to\mathcal O(V)\). The composite \(R\to B\to S\) is \(\beta\), so \(V\hookrightarrow f^{-1}(U)\xrightarrow{f}U\) is the morphism defined by \(\beta\).

**Evaluators [checked].** For each label \(j\), \(\varepsilon_j:=e_j\circ\mathrm{toS}:B\to k\) (`markedEval`) uses the **same** \(B\) and the **same** `toS` for every \(j\). It is the \(k\)-point \(v_j\in V(k)\subseteq f^{-1}(U)(k)\) defined by \(e_j\). Its restriction to \(R\) is \(e_j\circ\beta\) (`markedEval_comp_algebraMap`).

**Link to the original marking [checked conditional].** Suppose the separate local check \(e_j\circ\beta=s_j\) is supplied. Then \(\varepsilon_j|_R=s_j\) (`markedEval_restrict_eq_residue`). Geometrically, \(f(v_j)\) is the original marked point \(u_j\) of \(U\), and \(v_j\) is one of the \(k\)-rational points of the full fibre \(f^{-1}(u_j)\). That local equality is **not assumed** anywhere else.

---

## Scope and remaining items
- **Not formalized (prose only):** normalization of \(\mathbb P^1\), the quotient \(E/M\), étaleness of quotients with free action, genus and its base-change invariance, Hurwitz's formula, extension of rational maps, descent of étaleness, and the identification \(H=\) `liftGroup`\((M')\) in terms of points (§1(a)–(d)). Mathlib at this version lacks these algebraic-geometry APIs.
- **Not claimed:** any identification with a formal theta-root model, line/frame, infinite covering graph, theta tower or marked tempered fibre. Nor is the local equality \(e_j\circ\beta=s_j\) claimed.
