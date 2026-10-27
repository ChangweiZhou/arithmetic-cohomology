# Q0: the original finite level and the infinite graph factorization

Versions: Lean 4.28.0, Mathlib `v4.28.0` (commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`).
The Lean file `RequestProject/GateAQ0FiniteByZ.lean` contains self-contained group lemmas. They are
helpers only. They do not construct any cover, `EtaleCode`, `ModelCode` or `CoveringCode`.

Status labels used below:
* **[L]**: proved in Lean, in `RequestProject/GateAQ0FiniteByZ.lean`.
* **[M]**: a mathematical derivation given here from the explicit data, not formalized.
* **[S]**: a source datum that the local 4.32 formalization must check against EtTh. I could not
  read EtTh, so I name these data instead of assuming them.
* **[C]**: a conditional route. It needs a specific theorem or equation that is not yet available.

Nothing here claims E, hJoint, Gate A closure, sheaf gluing or a global tempered object.

---

## 0. The explicit data used

Notation is kept from the prompt: \(K/\mathbb{Q}_p\) finite, \(q=q_X\in K\) with \(v(q)>0\), and
\(X\) the (1,1) curve \(E_q\setminus\{O\}\). The roots \(q^{1/n}\) are fixed coherently, with
\((q^{1/nM})^M=q^{1/n}\), and likewise for the roots of unity and for one chosen \(\varepsilon_N\)
with \(\varepsilon_N^N=-1\) and \(\varepsilon_{N'}^{N'/N}=\varepsilon_N\). These are the only root
choices made. They are the "coherent roots" the prompt says to retain; no new scalar root is
introduced.

**[S1] Uniformized model of \(Y\to X\).** The generic fibre of \(Y\) is
\(\mathbb{G}_m^{an}\setminus q^{\mathbb Z}\) with coordinate \(U\). The deck generator \(1\in\mathbb Z\)
of the *normalized* graph character acts by \(\sigma: U\mapsto qU\), and the component of
\(|U|=|q|^j\) is labelled \(j\). This is the standard Tate description behind EtTh l.414–485. The
orientation sign (\(U\mapsto qU\) versus \(U\mapsto q^{-1}U\) as \(+1\)) has to be matched with
`GateAGraphCharacter.graphCharacter`.

**[S2] Levels.**
* \(Y_n\): coordinate \(V_n\) with \(V_n^n=U\), over \(K_n=K(\zeta_n,q^{1/n})\). The cusp-normalized
  section fixes \(V_n\) (EtTh l.560–620).
* \(\ddot Y_N=Y_{2N}\otimes\ddot J_N\): coordinate \(W=V_{2N}\), so \(W^{2N}=U\), \(V_N=W^2\), and
  \(\ddot U:=W^N\) satisfies \(\ddot U^2=U\).

**[S3] Theta datum.** \(\theta(\ddot U)=\sum_{n\in\mathbb Z}(-1)^n q^{n(n+1)/2}\ddot U^{2n+1}\). This
equals \(q^{-1/8}\sum(-1)^nq^{\frac12(n+\frac12)^2}\ddot U^{2n+1}\), and its coefficients lie in
\(\mathbb Z[q]\subset K\). It is a unit on \(\ddot Y\), because its zeros \(\ddot U^2\in q^{\mathbb Z}\)
are the cusps. It satisfies, by direct reindexing (checked below):
\[\theta(q^{1/2}\ddot U)=-q^{-1/2}\ddot U^{-2}\theta(\ddot U),\qquad
\theta(q^{k/2}\ddot U)=(-1)^kq^{-k^2/2}\ddot U^{-2k}\theta(\ddot U),\qquad \theta(-\ddot U)=-\theta(\ddot U).\]
The theta-root cover is \(\vartheta^N=\theta\). **The exact datum to verify** is that EtTh's
\(s_1\in L_1\), read through \(\ddot L_N=L_N|_{\ddot Y_N}\cong L_{2N}^{\otimes2}\), is \(\theta\) in
this trivialization, up to a constant in \(K^\times\). Equivalently, \(Z_N\times_{Y_N}\ddot Y_N\) is
given by \(\vartheta^N=\theta\). A constant \(c\) changes the formulas below only by \(\gamma\)-cocycles
\(\gamma(c^{1/N})/c^{1/N}\in\mu_N\). It does not change \(Q_N\), the finiteness or the lattice
conclusions, but it does change the explicit \(u\)-components.

Check of the functional equation [M]: substitute \(q^{1/2}\ddot U\). The exponent becomes
\(\tfrac12(n+\tfrac12)^2+\tfrac12(2n+1)=\tfrac12(n+\tfrac32)^2-\tfrac12\). Reindex \(n\mapsto n+1\),
which gives the sign \(-1\) and the factor \(\ddot U^{-2}\). Iterating \(k\) times gives the factor
\((-1)^k q^{-k/2-k(k-1)/2}\ddot U^{-2k}\).

**Constants.** \(\ddot J_N=K_{2N}(a^{1/N}:a\in K_{2N})\). It is finite, because \(K_{2N}^\times/(K_{2N}^\times)^N\)
is finite for a \(p\)-adic field. It is Galois over \(K\), because \(K_{2N}/K\) is Galois, the set
of \(a\)'s is Galois-stable and \(\mu_N\subset K_{2N}\). Also \(J_N\subset\ddot J_N\), since
\(K_N\subset K_{2N}\). So the composite constant field of \(\ddot Z_N\) is \(\ddot J_N\) itself, not
a product.

---

## 1. Deck sequence of \(\ddot Z_N\to X\) [M, on S1–S3]

Function field (fibrewise): \(\ddot J_N(W)(\vartheta)\), with \(\vartheta^N=\theta(W^N)\). Set
\(\kappa(\gamma)=\gamma(q^{1/2N})/q^{1/2N}\in\mu_{2N}\) and let \(\chi_{cyc}\) be the mod-\(2N\)
cyclotomic character. Both are defined for \(\gamma\in G:=\mathrm{Gal}(\ddot J_N/K)\).

**Elements.** For \(k\in\mathbb Z\), \(\zeta\in\mu_{2N}\), \(\gamma\in G\) and \(u\in\mu_{2N}\) with
\[u^N=\zeta^N(-1)^k,\]
define \(g=(k,\zeta,\gamma,u)\) as the \(\gamma\)-semilinear automorphism
\[W\mapsto \zeta q^{k/2N}W,\qquad \vartheta\mapsto u\,q^{-k^2/2N}W^{-2k}\,\vartheta .\]
This is well defined: applying \(g\) to \(\theta(W^N)\) gives
\(\theta(\zeta^Nq^{k/2}\ddot U)=\zeta^N(-1)^kq^{-k^2/2}W^{-2kN}\theta\), and this is the \(N\)-th
power of the image of \(\vartheta\). Every element lies over \(X\), because \(U=W^{2N}\mapsto q^kU\).

**Composition law** (computed by applying \(g_1\) after \(g_2\)):
\[(k_1,\zeta_1,\gamma_1,u_1)(k_2,\zeta_2,\gamma_2,u_2)=
\bigl(k_1+k_2,\;\zeta_1\gamma_1(\zeta_2)\kappa(\gamma_1)^{k_2},\;\gamma_1\gamma_2,\;
u_1\gamma_1(u_2)\kappa(\gamma_1)^{-k_2^2}\zeta_1^{-2k_2}\bigr).\]
The geometric part (\(\gamma=1\)), in additive logarithms, is the law `geoMul`. Its associativity
is `geoMul_assoc` [L]. I also checked the full law for associativity on an explicit finite model of
\(G\) (\(\mathrm{Aff}(\mathbb Z/2N)\)) for \(N\le4\). That check was exploratory and is not part of
the Lean artifact.

**Extension.** \(\Gamma_N:=\{(k,\zeta,\gamma,u)\}\). The map \(g\mapsto k\) is a surjective
homomorphism onto the original (normalized) graph \(\mathbb Z\). Its kernel is
\[Q_N=\{(0,\zeta,\gamma,u)\}=A_N\rtimes G,\qquad
A_N=\{(\zeta,u)\in\mu_{2N}^2:\ u^N=\zeta^N\}=\mu_{2N}\times_{\mu_2}\mu_{2N}.\]
Here \(G\) acts on \(A_N\) through \(\chi_{cyc}\), and \(|Q_N|=2N^2\,[\ddot J_N:K]\).

The source sequences can be read off from this:
* \(A_N\) has the subgroup \(\{(1,u):u\in\mu_N\}\), which is \(\Delta_\Theta\otimes\mathbb Z/N\)
  (\(Z_N/Y_N\)).
* \(A_N\to\mu_{2N}\), \((\zeta,u)\mapsto\zeta\), is the geometric group of \(Y_{2N}/Y\). It contains
  \(\mu_N=\) the geometric group of \(Y_N/Y\) via \(V_N=W^2\mapsto\zeta^2V_N\).
* \(\mu_{2N}/\mu_N=\mathbb Z/2\) is \(\ddot Y_N/Y_N\).

So the composite kernel is the fibre product \(A_N\), of order \(2N^2\), and it is not the naive
coordinate product \(\mu_N(Y_N)\times\mathbb Z/2\times\mu_N\) as a \(\Gamma_N\)-module. Abstractly,
\(A_N\cong\mathbb Z/2N\times\mathbb Z/N\) via \((\zeta_{2N},\zeta_{2N})\) and \((1,\mu_N)\), but the
\(t\)-action below does not respect such a splitting. The arithmetic quotient is \(G\), not
\(\mathrm{Gal}(J_N/K)\times\mathrm{Gal}(\ddot J_N/K_{2N})\).

**Galois.** \(Q_N\) acts simply transitively on the fibres of \(\ddot Z_N\to Y\), since its order
equals the degree \(2N\cdot N\cdot[\ddot J_N:K]\). Together with \(\Gamma_N\twoheadrightarrow\mathbb Z\)
this shows that \(\ddot Z_N\to X\) is Galois with group \(\Gamma_N\), and
\[1\to Q_N\to\Gamma_N\to\mathbb Z\to1 .\]
\(Z_N\to X\) alone is generally *not* Galois. To lift \(\sigma\) one needs an \(N\)-th root of the
automorphy factor \(-q^{-1/2}\ddot U^{-2}\), which requires \(\ddot U^{1/N}=W\) (that is, \(Y_{2N}\))
and \(q^{1/2N}\in K_{2N}\). This is why the doubled level appears.

**Basepoints.** \(\Gamma_N\) is an automorphism group of a cover, so it involves no basepoint.
Identifying it with \(\Pi_X^{tp}/\Pi_{\ddot Z_N}^{tp}\) depends on a basepoint only up to inner
automorphisms. The extension is canonical. \(\Lambda\) (§2) is central, so it is independent of
conjugation. The lift \(t\) depends on the coherent choices of \(q^{1/2N}\) and \(\varepsilon_N\).

---

## 2. The finite-by-\(\mathbb Z\) construction

**Generic part [L].** Take any group with a surjective \(\chi:\Gamma\to\mathbb Z\), a finite kernel
\(Q\), and \(t\) with \(\chi(t)=1\). Then:
* `exists_conj_period` gives some \(m>0\) such that \(t^m\) centralizes \(Q\). One can take the order
  of conjugation by \(t\) on \(Q\); `conj_period_mul` gives every multiple of it.
* `pow_central`: \(t^m\) is central in \(\Gamma\).
* `lattice_inf_ker`: \(\Lambda\cap Q=1\).
* `lattice_injective`: \(\Lambda=\langle t^m\rangle\cong\mathbb Z\).
* `lattice_index`: \([\Gamma:\Lambda]=m\,|Q|\).
* `lattice_mono`: \(m\mid m'\Rightarrow\langle t^{m'}\rangle\le\langle t^m\rangle\).

**The coherent lift.** \(t=(1,1,1,\varepsilon_N)\), that is,
\[t:\;W\mapsto q^{1/2N}W,\qquad \vartheta\mapsto\varepsilon_N q^{-1/2N}W^{-2}\vartheta,\qquad
\ddot J_N\text{-linear}.\]
It maps to the normalized graph generator \(1\). Note that \(u=1\) is *not* allowed here, because
\(u^N\) must be \(-1\).

**Conjugation [M].** Solve \(tq=q't\) with the law:
\[t(\zeta,\gamma,u)t^{-1}=\bigl(\zeta\kappa(\gamma)^{-1},\ \gamma,\ u\,\zeta^2\kappa(\gamma)^{-1}\varepsilon_N^{\,1-\chi_{cyc}(\gamma)}\bigr),\]
\[c^j(\zeta,\gamma,u)=\bigl(\zeta\kappa^{-j},\gamma,u\,\zeta^{2j}\kappa^{-j^2}\varepsilon_N^{\,j(1-\chi_{cyc}(\gamma))}\bigr).\]
On the geometric part this is \((\zeta,u)\mapsto(\zeta,u\zeta^2)\). The commutator of the lifted
translation with \(\mu_{2N}\) lands in the theta \(\mu_N\), which is the theta-Heisenberg relation.
`geo_conj` [L] checks the geometric case. Since \(\chi_{cyc}(\gamma)\) is odd, \(\varepsilon^{1-\chi}\in\mu_N\).

**Theorem (period) [M; geometric core L].**
1. For *every* lift \(t'\) of \(1\), if conjugation by \(t'\) has trivial \(m\)-th power on
   \(Q_N\), then \(N\mid m\). The proof restricts to the normal subgroup
   \(A_N=\ker(\Gamma_N\to\mathbb Z\times G)\). There, conjugation by \(t'=q_0t\) is \(\gamma_0\circ c\), and \(\gamma_0\) commutes with
   \(c\). If \((\gamma_0c)^j=1\), comparing \(\zeta\)-components forces \(\chi_{cyc}(\gamma_0)^j\equiv1\)
   mod \(2N\). Comparing \(u\)-components then forces \(\zeta^{2j}=1\) for all \(\zeta\in\mu_{2N}\),
   that is, \(N\mid j\). The last step is `heisenberg_period_iff` [L].
2. For the coherent \(t\), \(c^{2N}=\mathrm{id}\) always. The minimal period is
   \[m_N=\begin{cases}N,& q^{1/2}:=(q^{1/2N})^N\in K\ (\text{i.e. } q \text{ a square in }K),\\
   2N,&\text{otherwise.}\end{cases}\]
   This is because \(c^N=\mathrm{id}\) iff \(\kappa(\gamma)^N=1\) for all \(\gamma\), iff \(G\) fixes
   \(q^{1/2}\). The factors \(\kappa^{-N^2}\) and \(\varepsilon^{N(1-\chi)}=(-1)^{\text{even}}\) are
   then trivial. An exploratory script on the explicit finite model gave \(m_N=2N\) in the generic
   case and \(m_N=N\) when \(G\) fixes \(q^{1/2}\), for \(N\le5\); that script is not part of the
   Lean artifact.

**Lattice.** \(t^k=(k,1,1,\varepsilon_N^k)\). So
\[t^{2N}:\ W\mapsto qW\ (U\mapsto q^{2N}U),\quad \vartheta\mapsto q^{-2N}W^{-4N}\vartheta;\qquad
t^{N}:\ W\mapsto q^{1/2}W,\quad\vartheta\mapsto -q^{-N/2}W^{-2N}\vartheta .\]
Take \(\Lambda_N:=\langle t^{m}\rangle\) with \(m\in\{m_N,2N\}\). It is central, infinite cyclic,
meets \(Q_N\) trivially, and
\[[\Gamma_N:\Lambda_N]=m\cdot 2N^2[\ddot J_N:K]\qquad(\text{e.g. }4N^3[\ddot J_N:K]\text{ for }m=2N).\]

---

## 3. The finite level \(B_N\) and the remaining graph cover [M, explicit; S3 needed]

Take \(m=2N\), which is uniform in \(N\) and valid for every \(q\). The quotient
\(\ddot Z_N/\Lambda_N\) is algebraic and explicit:

1. \(\ddot Y_N/\langle W\mapsto qW\rangle\) is the Tate curve \(E_q\) over \(\ddot J_N\) in the
   coordinate \(W\). The map to \(X\) is \(W\mapsto W^{2N}=U\), which is the isogeny \([2N]:E_q\to E_q\).
   It is algebraic, defined over \(K\), and étale over \(X\). Its preimage of \(X\) is
   \(E_q\setminus E_q[2N]\), where \(E_q[2N]=\mu_{2N}q^{\frac1{2N}\mathbb Z}/q^{\mathbb Z}\).
2. \(\theta(W^N)\) is a section of the line bundle \(\mathcal M^{\otimes N}\) on \(E_q\). Here
   \(\mathcal M\) is defined by the automorphy factor \(W\mapsto qW:\ \vartheta\mapsto q^{-2N}W^{-4N}\vartheta\),
   which is exactly the \(\vartheta\)-component of \(t^{2N}\), and \(\deg\mathcal M=4N\).
   The section \(\theta(W^N)\) has \(4N^2=\deg\mathcal M^{\otimes N}\) simple zeros, located exactly
   at \(E_q[2N]\).
3. \(C_N:=\{(P,y):P\in E_q\setminus E_q[2N],\ y\in\mathcal M_P,\ y^N=\theta(P)\}\) over \(\ddot J_N\).
   Viewed as a \(K\)-scheme over \(X\), it is finite étale of degree
   \([\ddot J_N:K]\cdot4N^2\cdot N=4N^3[\ddot J_N:K]=[\Gamma_N:\Lambda_N]\), and Galois with group
   \(H_N:=\Gamma_N/\Lambda_N\). This gives the candidate
   \[B_N=\mathcal O(C_N),\qquad H_N\to\mathrm{Aut}_X(C_N),\qquad H_N\twoheadrightarrow\mathrm{Gal}(\ddot J_N/K).\]
   The smooth compactification \(\bar C_N\) is the \(\mu_N\)-cyclic cover of \(E_q\) branched over
   \(E_q[2N]\).
4. The remaining graph cover is \(\ddot Z_N\to C_N\), with deck group \(\Lambda_N=\langle t^{2N}\rangle\cong\mathbb Z\).
   It is a shift by \(2N\) on the original graph labels, acting on \(\vartheta\) by the automorphy
   factor above. \(\Gamma_N\) acts on this covering because \(\Lambda_N\) is central. The
   \(H_N\)-equivariant `CoveringCode` is the special fibre of the normalized formal model of
   \(\ddot Z_N\), viewed as a \(\Lambda_N\)-covering of the special fibre of the finite model
   (§5). It carries the infinite chain and all finite sheets (\(A_N\), constants).

If \(q\) is a square in \(K\), \(m=N\) also works. In that case \(E\) has parameter \(q^{1/2}\),
the isogeny has degree \(2N^2\), and the index is \(2N^3[\ddot J_N:K]\). This presentation is
smaller, but it does not interpolate uniformly in \(q\).

**What is missing to make this `EtaleCode R`.** \(R\) is the repository's `Coordinate` ring and
\(A\) its `Acting` group. Three data are needed:
* (a) **[S]** an identification of \(R\) with \(\mathcal O(X)\), or with the appropriate localization
  or completion of it, at the native point;
* (b) **[S]** an identification of \(A\) with a quotient of \(\Gamma_N\) through which
  \(H_N\twoheadrightarrow A\). I do not know what `Acting` is, and I cannot verify surjectivity;
* (c) the comparison of \(\vartheta\) with the source \(s_N\) (S3).

A finite quotient of \(\Gamma_N\) alone does not give these.

---

## 4. Comparison with the accepted chart period \(2N\) [M + named data]

* \(\Lambda_{2N}=\langle t^{2N}\rangle\) maps under the *normalized* graph character onto
  \(2N\mathbb Z\). So, if the chart index \(i\) is the normalized graph label with the matching
  orientation, the chart shift \(i\mapsto i+2Nk\) is the \(U\)-shadow of \(t^{2Nk}\). The minimal
  period satisfies \(m_N\mid 2N\), with \(m_N=2N\) unless \(q\in K^{\times2}\), in which case
  \(m_N=N\). Every admissible period, for any lift, is divisible by \(N\). Hence
  **\(m\mid 2N\) holds for the coherent lift, and \(m=2N\) is a valid, not forced, choice.**
  "\(2N\mid m\)" is false in general. An arbitrary lift may need a larger \(m\), but always one with \(N\mid m\).
* **Raw versus normalized.** If the native deck character has image \(n\mathbb Z\) (\(n\neq0\)), then
  \(\Lambda\) has raw image \(nm\mathbb Z\). If the charts are indexed by the raw character, the
  2N-shift corresponds to the normalized shift \(2N/n\). This requires \(n\mid 2N\). It lies in
  \(\Lambda\) iff \(m\mid 2N/n\), and with \(m\in\{N,2N\}\) that forces \(n\in\{1,2\}\) (\(n=2\) only
  if \(q\) is a square). **Missing datum:** the value of \(n\) and the sign relating
  `graphCharacter` to the chart index. Kernel equality does not give it.
* **Root and theta action.** \(t^{2N}\) acts as \(W\mapsto qW\) on the root coordinate, and *nontrivially*
  on the theta root, by \(\vartheta\mapsto q^{-2N}W^{-4N}\vartheta\). Coefficient periodicity under the
  2N-shift (Charts17) matches only the \(W\)-component. Identifying the chart shift with an element
  of \(\Lambda\) also needs the \(\vartheta\)-component. That is exactly why the vertical \(\tau_i\) is
  not periodic and the geometric reindexing differs from the \(\tau\)-preserving lift. **Missing:**
  the comparison of the Charts17 root coordinate with \(W\) (including \(\zeta\)-normalization,
  \(W\) versus \(\zeta W\)) and of the signed coordinate with \(\vartheta\), up to the automorphy factor.
  Coefficient periodicity alone proves none of \(m=2N\), \(m\mid2N\) or \(2N\mid m\).

**All-\(N\) compatibility [M].** For \(N\mid N'\), coherent roots give \(W_N=W_{N'}^{N'/N}\),
\(\vartheta_N=\vartheta_{N'}^{N'/N}\) and \(\varepsilon_N=\varepsilon_{N'}^{N'/N}\). Then
\(\Gamma_{N'}\twoheadrightarrow\Gamma_N\) sends \(t_{N'}\mapsto t_N\). (Check:
\((q^{1/2N'}W_{N'})^{N'/N}=q^{1/2N}W_N\), and similarly for \(\vartheta\).) So
\(\Lambda_{N'}=\langle t_{N'}^{2N'}\rangle\mapsto\langle t_N^{2N'}\rangle\le\Lambda_N\)
(`lattice_mono` [L]), and the finite levels form a tower \(C_{N'}\to C_N\) indexed by divisibility.
The same holds with the minimal choice \(m_N\), because its rule is uniform in \(N\). No canonical
finite level is needed.

---

## 5. Projective model and algebraization

**Justified explicit route [M, standard theorems].**
1. Original projective model: the Tate curve's Weierstrass cubic \(\mathfrak E\subset\mathbb P^2_{\mathcal O_K}\),
   whose special fibre is a nodal cubic with one node. This matches "split stable of type (1,1)".
2. \(\mathfrak C_N:=\) the normalization of \(\mathfrak E\) in the function field of \(\bar C_N\),
   which is a finite extension of \(K(E)\). \(\mathcal O_K\) is a complete DVR, hence excellent, so
   the normalization is finite over \(\mathfrak E\) and therefore projective over \(\mathcal O_K\).
   An \(H_N\)-invariant ample sheaf is \(\bigotimes_{h\in H_N}h^*\pi^*\mathcal O(1)\), and a power of
   it gives an \(H_N\)-equivariant closed immersion into \(\mathbb P^M_{\mathcal O_K}\). \(H_N\) acts on
   \(\mathfrak C_N\) by functoriality of normalization, preserving \(j:C_N\hookrightarrow\mathfrak C_N\).
   No properness or effectivity theorem for formal quotients is used.
   Normalization is essential when \(p\mid 2N\), because \([2N]\) and the \(\mu_N\)-cover are then
   not étale on the special fibre.
3. **Comparison [C].** Normalization commutes with completion over excellent rings. So
   \(\widehat{\mathfrak C_N}\) is the normalization of \(\widehat{\mathfrak E}\) in \(C_N\), and the
   normalized formal model of \(\ddot Z_N\), with free proper \(\Lambda_N\)-action by shift \(2N\), is a
   \(\Lambda_N\)-covering of it. The remaining theorem is the identification of this normalized
   formal model with the *same* normalized source charts (GlobalCover/FormalSection), through S1–S3.

**The base ring \(O\).** I can verify the route only when \(O\) is a complete DVR, such as
\(\mathcal O_K\) or \(\mathcal O_{\ddot J_N}\). If `canonicalValuationSubring(localCompletion …)` is
not noetherian (for example \(\mathcal O_{\mathbb C_p}\)), then use the model over \(\mathcal O_K\) and
base change. It stays projective and finitely presented. Do not assume that \(O\) is noetherian.
**Missing:** a proof that `BaseValuation` is, or receives, \(\mathcal O_K\).

**Formal-algebraization route [C].** This route needs four things: a complete noetherian base, which
again requires that \(O\) be (or contain) a DVR; properness of the finite-level formal quotient;
an ample invertible sheaf on it; and Grothendieck existence. None of these is supplied by the
accepted local geometry. The explicit route above avoids all of them.

---

## 6. What is proved and what remains

| Item | Status |
|---|---|
| Generic finite-by-\(\mathbb Z\) lemmas (period, centrality, \(\Lambda\cap Q=1\), \(\Lambda\cong\mathbb Z\), index \(m\lvert Q\rvert\), refinement) | [L] |
| Geometric theta-Heisenberg law: associativity, conjugation, \(N\mid m\) criterion | [L] (explicit model) |
| \(\Gamma_N\), \(Q_N=A_N\rtimes G\), \(\lvert Q_N\rvert=2N^2[\ddot J_N:K]\), \(\ddot Z_N/X\) Galois | [M] on S1–S3 |
| \(m_N\in\{N,2N\}\) by whether \(q\) is a square; \(N\mid m\) for all lifts | [M] |
| \(B_N=\mathcal O(C_N)\) via \([2N]\) and \(\vartheta^N=\theta\); graph cover \(\Lambda=\langle t^{2N}\rangle\) | [M] |
| Projective \(H_N\)-model by normalization over \(\mathcal O_K\) | [M] (standard theorems) |
| S3 (\(s_1\leftrightarrow\theta\)), orientation and raw index \(n\), \(R\), \(A\), `BaseValuation` \(\supseteq\mathcal O_K\), completion comparison with source charts | open, local 4.32 |
