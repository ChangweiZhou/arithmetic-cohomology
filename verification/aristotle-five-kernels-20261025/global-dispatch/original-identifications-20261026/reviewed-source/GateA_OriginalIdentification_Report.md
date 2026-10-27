# Gate A: original identifications. Task I (normalization bridge and source diagnosis) and Task II (tensor gluing)

**Status labels.** **[Lean]** means checked in `RequestProject/OriginalIdentificationKernels.lean`, namespace `GateAKernels.OrigIdent`, under Lean 4.28.0 with Mathlib `v4.28.0` (commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`). It has **not** been compiled under your local 4.32, so that check is still required. **[Informal]** means a mathematical derivation that is not machine-checked. **[Original obligation]** means a comparison with the original objects that is *not* proved here.

Nothing in this report constructs canonical E, the H-orbit or hJoint, and nothing here closes E/hJoint.

---

## TASK I. Native integral-closure bridge

Notation: \(A_0 := k[x_G]\). \(R := \) the integral closure of \(A_0\) in \(L = \mathrm{geomField}(E,n,M)\). \(e := \mathrm{effLevel}(n)\), which is kept separate from \(n\) and from \(\ell\) throughout.

### I.1 Normalization transport

**Statement [Lean].** Let \(A_0\) be a commutative ring and \(L, F\) commutative \(A_0\)-algebras. Let \(\varphi : L \to F\) be an \(A_0\)-algebra map. Let \(B\) be an \(A_0\)-algebra with an algebra map \(\iota : B \to F\) such that the scalar tower \(A_0 \to B \to F\) commutes and \(B\) is integrally closed in \(F\). (`IsIntegrallyClosedIn B F` includes injectivity of \(\iota\). It follows from "\(B\) is a normal domain and \(F = \mathrm{Frac}(B)\)"; see `transportOfNormal`.) Then:

* `exists_mem_of_integral`: \(\varphi(R) \subseteq \iota(B)\). *Proof:* if \(r\) is integral over \(A_0\), then \(\varphi(r)\) is integral over \(A_0\), hence over \(B\) (tower top), hence lies in \(B\).
* `transport : R →ₐ[A₀] B` is the restriction map.
* `algebraMap_transport`: \(\iota(\mathrm{transport}(r)) = \varphi(r)\). This is the exact value equation.
* `transport_unique`: any ring map \(g : R \to B\) with \(\iota \circ g = \varphi|_R\) equals `transport`. This holds even for plain ring maps, so \(A_0\)-linearity is forced.
* `transport_algebraMap`: \(\mathrm{transport}(a) = a\) for \(a \in A_0\). This is scalar/base compatibility.
* `transport_equivariant`: suppose \(\sigma \in \mathrm{End}_{A_0}(L)\), \(\tau_F \in \mathrm{End}_{A_0}(F)\) and \(\tau_B \in \mathrm{End}_{A_0}(B)\) satisfy \(\tau_F\varphi = \varphi\sigma\) and \(\iota\tau_B = \tau_F\iota\). Then \(\mathrm{transport}\circ\sigma|_R = \tau_B\circ\mathrm{transport}\). **This does not construct any \(\tau\).** In particular it does not show that every element of native \(A = \mathrm{Aut}(\Omega/F)/\mathrm{Aut}(\Omega/L)\) lifts.
* Maximal choice: \(B := \) the integral closure of \(A_0\) in \(F\). This needs no further hypothesis (Mathlib instance), and transport is then just restriction of integral closures.

**Pure algebraic consequences** (proved): containment, existence, uniqueness, value equation and base compatibility, given the hypotheses above.

**Hypotheses that remain original obligations** (not proved here, and not encoded as field names):

1. **[Original obligation] The embedding.** We need a field embedding \(\Phi : \mathrm{QFieldX} \to F_{\mathrm{source}}\) whose restriction \(\varphi = \Phi|_L\) is \(A_0\)-linear. Because \(A_0\) is a polynomial ring, this is exactly the single equation
   \[\Phi(x_G) = \text{the given image of } x_G \text{ in } F_{\mathrm{source}}.\]
   See I.3 for the precise source equation.
2. **[Original obligation] The denominator condition.** \(A_0 \to F_{\mathrm{source}}\) must factor through \(B\), i.e. \(\Phi(x_G) \in B\). This is the puncture condition of I.2.
3. **[Original obligation] Normality and fraction field of \(B\).** If \(B\) is defined as an integral closure, these come for free. Identifying that algebraic \(B\) with a geometric coordinate ring (an analytic or algebraic affine source curve) is a separate comparison.

There is no requirement that \(L \to F_{\mathrm{source}}\) be onto, finite or Galois, and none is used.

### I.2 Exact puncture preimage from the division relation [Informal]

Write \(Q = Q_n\) and \(x_Q = x(Q)\). On the original \(E\), for the effective level \(e\):
\[x_G = x([e]Q) = \frac{\Phi_e(x_Q)}{\Psi_e^2(x_Q)},\]
where \(\Phi_e\) is monic of degree \(e^2\), \(\Psi_e^2\) has degree \(e^2-1\) and leading coefficient \(e^2\), and both are formed with the **original \(E\)'s** \(a_i\). (Mathlib's names are `WeierstrassCurve.Φ` and `WeierstrassCurve.ΨSq`.)

* **No cancellation.** For nonsingular \(E\) (\(\Delta \neq 0\)), \(\Phi_e\) and \(\Psi_e^2\) have no common root. This is the standard fact that \(\phi_e\) and \(\psi_e^2\) are relatively prime. Since \(k\) has characteristic 0, \(e^2 \neq 0\) and the degrees are exact.
* **Pole set of \(x_G\) on the Q-curve.** Poles of \(x_G\) occur exactly at the zeros of \(\Psi_e^2(x_Q)\), i.e. \(Q \in E[e]\setminus\{O\}\), together with the poles of \(x_Q\), i.e. \(Q = O\). So the puncture preimage is exactly the full \(E[e]\): \(e^2\) geometric points, with **all** components kept. Each point has multiplicity \(2\) in \(\mathrm{div}_\infty(x_G)\), giving total pole degree \(2e^2 = [\mathrm{QFieldX} : k(x_G)]\).
* **In source coordinates.** Suppose \(x_Q\) pulls back to \(N/D\) with \(N = V.u^2 A_0^\sharp + V.r\,D\). (I write \(A_0^\sharp\) for your theta numerator "A0" to avoid a clash with \(A_0 = k[x_G]\).) Homogenize: \(\tilde\Phi_e(N,D) = D^{e^2}\Phi_e(N/D)\) and \(\tilde\Psi_e(N,D) = D^{e^2-1}\Psi_e^2(N/D)\). Then
  \[x_G \mapsto \frac{\tilde\Phi_e(N,D)}{D\,\tilde\Psi_e(N,D)}.\]
  The literal denominator is \(D\cdot\tilde\Psi_e(N,D)\). This is not "an arbitrary theta polynomial". Its zero set, after removing common zeros of \(N\) and \(D\), is the source preimage of \(E[e]\).

  **Cancellation at common zeros of \(N\) and \(D\).** Since \(\tilde\Phi_e(N,0) = N^{e^2}\), the fraction can be indeterminate only where \(N = D = 0\). There the correct test is valuative: \(P\) is a puncture iff \(v_P(\tilde\Phi_e) < v_P(D\tilde\Psi_e)\), equivalently iff \(P\) maps into \(E[e]\). Inverting \(D\tilde\Psi_e\) wholesale would wrongly delete any such common zero that is not a puncture. So the exact puncture set is \(\pi_Q^{-1}(E[e])\), not \(\{D\tilde\Psi_e = 0\}\).
* **Is a norm or product over \(M\) needed?** Not for the transport. \(x_G \in k(x_G) \subseteq F \subseteq L\) is already invariant, and \(A_0 \subseteq R\). The transport needs only the condition \(\Phi(x_G) \in B\), i.e. \(B\) avoids \(\pi_Q^{-1}(E[e])\). The denominator \(\Psi_e^2(x_Q)\) lies in \(\mathrm{QFieldX}\), and in general not in \(L\).
  * If one wants a denominator inside \(L\) (e.g. to localize \(R\) itself), use \(N_{\mathrm{QFieldX}/L}(\Psi_e^2(x_Q))\), the product over the \(H_{\mathrm{false}}\)-conjugates. This is only needed for such localizations.
  * Conversely, inverting \(\Psi_e^2(x_Q)\) alone does not make \(R\) bigger. \(R\) is the full integral closure of the *unlocalized* \(A_0\).
* **Maximal \(B\).** The geometric meaning of \(B := \) the integral closure of \(A_0\) in \(F_{\mathrm{source}}\) is the ring of the normalized source minus \(\pi^{-1}(E[e])\), i.e. minus the preimage of \(x_G = \infty\). Matching that with a concrete source affine is an **[Original obligation]**, for example an analytic-to-algebraic comparison for the Tate source.

### I.3 Projection and lattice diagnosis [Informal]

Setup: Tate curve \(T = \mathbb G_m/q^{\mathbb Z}\). Auxiliary \(C = \mathbb G_m/c^{\mathbb Z}\) with \(c^{2N} = q\), \(N = \ell\). The auxiliary map is \(p : C \to T\), \(u \mapsto u^{2\ell}\). The marked data are \(v_j = \tau^\ell z^j\), with \(v_j^2 = -z^{2j}\) (so \(\tau^{2\ell} = -1\)) and \(v_j^{2\ell} = -q^j\).

1. **Where each coordinate lives.** In the Tate group:
   * \(v_j^{2\ell} \equiv -1\) is the fixed 2-torsion base representative, and it equals \(p(v_j)\).
   * The varying \(\ell\)-division point is \(w_j := v_j^2\). Indeed \(w_j^\ell = v_j^{2\ell}\), i.e. \([\ell]w_j = p(v_j)\).

   So the Q-coordinate is \(u \mapsto u^2\), and the base map is \([\ell]\circ(u \mapsto u^2) = p\).
2. **The quotient \(c^{\mathbb Z}\) loses the Q-coordinate (for \(\ell \geq 2\)).** The map \(u \mapsto u^2\) is well defined on \(\mathbb G_m/\Lambda \to T\) iff \(\Lambda^2 \subseteq q^{\mathbb Z}\). Within \(c^{\mathbb Z}\), \(c^{2a} \in q^{\mathbb Z} = c^{2\ell\mathbb Z}\) iff \(\ell \mid a\), by comparing valuations, using \(v(c) \neq 0\).

   Concretely, \(x_T((cu)^2) = x_T(c^2u^2)\) differs from \(x_T(u^2)\): it is translated by \(c^2\), which has exact order \(\ell\) in \(T\) because \((c^2)^\ell = q\). Hence \(x(Q_n) = x_T(u^2) \notin k(C)\). Composing \(p\) with `markedFieldEquiv` does **not** give the \(Q_n\) map. Degree check: \(x_G\) has degree \(2e^2\) on the Q-curve but degree \(2\ell\) on \(C\).
3. **Correct same-source lift (derived, not chosen).** Take the largest sublattice of \(c^{\mathbb Z}\) compatible with squaring, \(\Lambda' = c^{\ell\mathbb Z}\) (note \((c^\ell)^2 = q\)). Set \(S' = \mathbb G_m/c^{\ell\mathbb Z}\), with maps
   * \(\rho : S' \to C\), \(u \mapsto u\): degree \(\ell\), deck group \(\langle c\rangle/\langle c^\ell\rangle \cong \mathbb Z/\ell\);
   * \(\psi : S' \to T\), \(u \mapsto u^2\): degree \(2\), kernel \(\{\pm 1\}\), since \(u^2 \in c^{2\ell\mathbb Z}\) iff \(u \in \pm c^{\ell\mathbb Z}\);
   * \(p\circ\rho = [\ell]\circ\psi\) as maps \(S' \to T\).
4. **All components (fibre product).** \(T \times_{[\ell],T,p} C = \{(w,u) : w^\ell \equiv u^{2\ell}\}\) has total degree \(2\ell^3\) over the base. It splits into exactly \(\ell\) geometric components \(S'_\zeta = \{w \equiv \zeta u^2\}\) for \(\zeta \in \mu_\ell\), since \(T[\ell]/\langle c^2\rangle \cong \mu_\ell\). Each \(S'_\zeta \cong \mathbb G_m/c^{\ell\mathbb Z}\) has degree \(2\ell^2\). Different \(\zeta\) give disjoint components (valuation argument). The marking \(Q = v_j^2\) selects \(\zeta = 1\) at that point; the other \(\zeta\) are genuine sheets and must be **kept, not deleted**. If \(\mu_\ell \not\subseteq k\), the \(k\)-components are the Galois orbits on \(\mu_\ell\).
5. **The exact source field equation to prove [Original obligation].** In \(F_{\mathrm{source}} = k(S'_\zeta)\) one must prove
   \[\psi_\zeta^*\,V^*\,\mathrm{marked}^{-1}(x_G) = \rho^*\Big(V.u^2\,\tfrac{A_0^\sharp}{D} + V.r\Big),\]
   i.e. \(x_E([e]\,V(\zeta u^2)) = x_E(V(u^{2\ell}))\). Using Tate uniformization as a *group* isomorphism (\([e] \leftrightarrow w \mapsto w^e\)), this becomes the monomial identity \((\zeta u^2)^e \equiv u^{2\ell} \pmod{q^{\mathbb Z}}\) for all \(u\). That holds **iff \(e = \mathrm{effLevel}(n) = \ell\)** (and then \(\zeta^\ell = 1\) holds automatically).
   * So \(\mathrm{effLevel}(n) = \ell = N\) is a necessary original equation and is not assumed here.
   * If it fails, no component of this \(C\) works, and the auxiliary exponent must be \(2e\) rather than \(2N\).
   * The other comparisons still needed: (a) group-isomorphism Tate uniformization and the identification \(V\cdot E = T\) with the original marked point; (b) identifying \(x(Q_n)\) with \(x_T(\zeta u^2)\) under the marked isomorphism (the \(v_j\) relations give this pointwise at the marked points, not as a field identity); (c) the analytic-to-algebraic comparison for \(S'\).
6. **Pullback and normalization construction, conditional on 5.** \(\Phi := \psi_\zeta^*\circ V^*\circ\mathrm{marked}^{-1} : \mathrm{QFieldX} \to k(S'_\zeta)\). Take \(B := \) the integral closure of \(k[x_G]\) in \(k(S'_\zeta)\). The I.1 transport then gives \(R \to B\), and its punctures are
   \[\pi^{-1}(E[e]) = \{u : u^{2\ell} \in q^{\mathbb Z}\} = \mu_{2\ell}\,c^{\mathbb Z}/c^{\ell\mathbb Z}:\]
   \(2\ell^2\) points, unramified. Of these, \(\pm c^{\ell\mathbb Z}\) are the poles of \(x_Q\), and the other \(2\ell^2 - 2\) are zeros of \(\Psi_e^2(x_Q)\). Cross-check: \(2(e^2-1) + 2\) with \(e = \ell\). The period \(c^{\ell\mathbb Z}\) and degree \(\ell\) over \(C\) are *derived* from \(c^{2\ell} = q\) and the marking \(v_j^2\). They are not invented.

**Separate obligation, unchanged.** Nothing above gives surjectivity onto \(A\) or a model extension. A later finite level still needs a subgroup \(H \leq \mathrm{SemilinearAut}(R,A,B)\) mapping onto the unchanged native \(A\), plus a genuine \(H\)-action on the original graph cover. Here `transport_equivariant` only checks compatibility once such pairs exist. The deck group \(\mathbb Z/\ell\) of \(\rho\) and the \(\mu_\ell\) labels are visible candidates, but whether they map onto \(A\) is **not** claimed.

---

## TASK II. Concrete tensor gluing \(f_{mn}^*Q_n \cong Q_m^{\otimes k}\) [Informal, with Lean leaves]

**Data.** \(k = m/n\). \(U_{n,i}\) is the original chart cover. \(c_n(i,i+1) = T_{n,(i,i+1)}^2\) and \(c_n(i+1,i) = T^{-2}\) in the actual overlap section ring, \(c_n(i,i) = 1\), and non-adjacent overlaps are empty. Convention: \(s_i = c_n(i,j)s_j\), so \(e_{n,j} = c_n(i,j)e_{n,i}\). Cocycle check: \(c(i,j)c(j,i) = 1\). Triple overlaps of three distinct indices are empty, so there are no other conditions.

**Step 1: frames of the pullback.** Take \(V_i := U_{m,i} \subseteq f^{-1}U_{n,i}\) (inclusion only, not equality). Then \(f^*Q_n|_{V_i} = \mathcal O_{V_i}\cdot f^*e_{n,i}\), because \(Q_n|_{U_{n,i}} = \mathcal O e_{n,i}\) and pullback commutes with restriction. On \(V_i \cap V_j \subseteq f^{-1}(U_{n,i}\cap U_{n,j})\):
\[f^*e_{n,j} = \big(f^\#c_n(i,j)\big)\big|_{V_i\cap V_j}\, f^*e_{n,i}.\]
* Non-adjacent: \(V_i \cap V_j = U_{m,i}\cap U_{m,j} = \varnothing\), so there is nothing to check.
* Adjacent: the restriction of \(f\) to the completed overlap is the open-immersion lift, i.e. the completed T-power map, so \(f^\#(T_n) = T_m^k\). Hence \(f^\#(T_n^2) = (T_m^2)^k\) (**[Lean]** `pulled_forward`). Reverse orientation, for units: \(f^\#(T_n^{-2}) = (T_m^{-2})^k\) (**[Lean]** `pulled_reverse`). Self: \(f^\#(1) = 1\).
* Constants enter only through \(\sigma_{nm}\). This is consistent with the chart equation, since \(\sigma(q_n) = q_m^k = (x_my_m)^k = f^\#(x_ny_n)\). The transitions contain no constants.

So the pulled cocycle is \(f^\#c_n = c_m^k =: d\) on every \(V_i\cap V_j\).

**Step 2: frames of the target.** \(Q_m^{\otimes k}|_{V_i} = \mathcal O\cdot e_{m,i}^{\otimes k}\). Since \(e_{m,j} = c_m(i,j)e_{m,i}\), multilinearity gives \(e_{m,j}^{\otimes k} = c_m(i,j)^k e_{m,i}^{\otimes k}\), i.e. the target is the twist by \(d\). The iterated version (one factor at a time) gives the same frames, via the canonical associators.

**Step 3: local maps agree on every overlap.** Define \(\phi_i : f^*Q_n|_{V_i} \to Q_m^{\otimes k}|_{V_i}\) by \(f^*e_{n,i} \mapsto e_{m,i}^{\otimes k}\). On \(V_i\cap V_j\), both \(\phi_i\) and \(\phi_j\) are \(\mathcal O\)-linear maps out of a free rank-1 module, so it suffices to compare them on the generator \(f^*e_{n,j}\):
\[\phi_j(f^*e_{n,j}) = e_{m,j}^{\otimes k} = d(i,j)\,e_{m,i}^{\otimes k}, \qquad \phi_i(f^*e_{n,j}) = \phi_i\big(d(i,j)f^*e_{n,i}\big) = d(i,j)\,e_{m,i}^{\otimes k}.\]
These are equal. This covers both orientations \((i,j) = (i,i\pm1)\) and \(i = j\).

In coefficient form (**[Lean]** `frameMap`, `frameFix`): local maps \(s_i \mapsto h_is_i\) are compatible iff \(h_i\,c(i,j) = d(i,j)\,h_j\) on overlaps. With fixed frames \(h_i = 1\), so the condition is exactly \(c = d\) (`cocycle_eq_of_frameFix`). There is no room for an independent scalar.

**Step 4: gluing, inverse, uniqueness.** \(\mathcal{H}om_{\mathcal O}(f^*Q_n, Q_m^{\otimes k})\) is a sheaf, and the \(V_i\) cover \(C_m\). So the \(\phi_i\) glue to a unique \(\phi\). The local inverses \(\psi_i : e_{m,i}^{\otimes k} \mapsto f^*e_{n,i}\) pass the same check and glue to \(\psi\). The composites \(\psi\phi\) and \(\phi\psi\) are the identity on each \(V_i\), hence globally. Uniqueness: any \(\mathcal O\)-linear \(\Phi\) with \(\Phi|_{V_i}(f^*e_{n,i}) = e_{m,i}^{\otimes k}\) for all \(i\) agrees with \(\phi\) on a cover, so \(\Phi = \phi\).

**Step 5: identity and coherence.**
* **Identity.** For \(n = m\) we have \(k = 1\) and \(f = \mathrm{id}\), and \(\phi\) sends \(e_i\) to \(e_i^{\otimes 1}\). Under the canonical isomorphism \(Q^{\otimes 1} \cong Q\), \(\phi\) is the identity.
* **Coherence.** For \(n \mid m \mid l\), let \(k_1 = m/n\), \(k_2 = l/m\) and \(k = l/n = k_1k_2\) (this equation is retained). Also \(f_{ln} = f_{mn}\circ f_{lm}\). On \(W_i = U_{l,i} \subseteq f_{lm}^{-1}U_{m,i} \subseteq f_{ln}^{-1}U_{n,i}\), the two routes act on frames as follows:
  * via the canonical isomorphism \(f_{lm}^*f_{mn}^* \cong f_{ln}^*\), then \(\phi^{ln}\): \(f_{lm}^*f_{mn}^*e_{n,i} \mapsto f_{ln}^*e_{n,i} \mapsto e_{l,i}^{\otimes k}\);
  * via \(f_{lm}^*\phi^{nm}\), then \(f_{lm}^*(Q_m^{\otimes k_1}) \cong (f_{lm}^*Q_m)^{\otimes k_1}\), then \((\phi^{ml})^{\otimes k_1}\), then the associator \((Q_l^{\otimes k_2})^{\otimes k_1} \cong Q_l^{\otimes k_1k_2}\): \(\mapsto f_{lm}^*(e_{m,i}^{\otimes k_1}) \mapsto (f_{lm}^*e_{m,i})^{\otimes k_1} \mapsto (e_{l,i}^{\otimes k_2})^{\otimes k_1} \mapsto e_{l,i}^{\otimes k}\).

  Both send the generator to the same generator on every \(W_i\), so they are equal globally by the uniqueness in Step 4. The transition-level check is \(f_{lm}^\#f_{mn}^\#(T_n^2) = (T_l^2)^{k_1k_2}\) (**[Lean]** `pulled_comp`). Composing frame-fixing comparisons gives a frame-fixing comparison (**[Lean]** `frameFix_comp`). No global marking is used anywhere.

**Scope boundary (still LOCAL work, not inferred).** Still to do:
* identifying \(Q_n\) with EtTh's prescribed doubled line (component degree/Pic), and the fixed marking \(L_n^n \cong L_1\);
* base change to the full \(\mathcal O_J\);
* the original \(s_n/R_n\);
* the distinct inherited Prop 1.1 lift versus the \(\tau\)-preserving Lemma 1.2 lift. These are **not** both chosen \(\tau\)-preserving.

No graph, sheet, sign, root or common-zero factor has been removed. Canonical E, the H-orbit and hJoint are not claimed.

---

## Lean artifact

* File: `RequestProject/OriginalIdentificationKernels.lean`, 188 lines. Its single import is `Mathlib.RingTheory.IntegralClosure.IntegrallyClosed`.
* SHA256: `ec543d8b9395d6f6da9219a01ce31a33079f77eaa3d1227afec67ed61a125212`.
* Build: `lake build RequestProject.OriginalIdentificationKernels` reports "Build completed successfully" with no errors.
* It contains no `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by`.
* `#print axioms` for every exported declaration gives only a subset of `propext`, `Classical.choice`, `Quot.sound`. The transport declarations use all three; `frameMap` and `cocycle_eq_of_frameFix` use none; the `pulled_*` lemmas use `propext` only.
* Still required: recompilation under your local 4.32.
