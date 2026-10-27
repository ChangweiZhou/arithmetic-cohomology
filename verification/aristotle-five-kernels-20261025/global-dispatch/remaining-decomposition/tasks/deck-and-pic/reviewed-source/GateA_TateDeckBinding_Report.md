# Part 1 — tate-deck-binding: the Tate isogeny diagram, its skeleton deck character, and the model comparison still needed

**Scope.** This part computes the skeleton maps, winding degrees, the full pullback cover and the native lift for the diagram \(E_p\xrightarrow{a}E_q\xrightarrow{b}E_q/M\xrightarrow{c}E_q\). It does **not** identify the original special-fibre deck torsor with the skeleton cover. That is an original-model comparison; §4 says exactly what it needs. Nothing here claims that the original character has image \(l\mathbb Z\), or that a theta-root TempObj has been built. Part 2 is independent and is reported separately in `GateA_FormalPicMarking_Report.md`. The two parts were done one after the other, not in parallel.

## 0. Versions, Lean status and boundary

* **Compiler.** Lean 4.28.0, Mathlib `v4.28.0` (commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`). This was not run under your 4.32 pin, so a re-check there is still needed.
* **Kernel file.** `RequestProject/TateDeckBinding.lean`, 400 lines, namespace `GateAKernels.TateDeckBinding`. Its header is `module` / `public import Mathlib`, and it has no other imports.
* **SHA256:** `7b468a21452c2b40d8b26850f1fd73dd0407797c9845195d7f57fd2cf1a12df6`.
* **Build.** The module builds with no errors and no warnings. It contains no `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by`.
* **`#print axioms`.** Every exported theorem uses a subset of `[propext, Classical.choice, Quot.sound]`:
  * `composite_formula` and `cb_eq_mul_l` use no axioms;
  * `c_lattice` and `composite_lattice` use `[propext]`;
  * `compLabel_srcDeck`, `compLabel_tau` and `tau_transitive` use `[propext, Quot.sound]`;
  * all the others use `[propext, Classical.choice, Quot.sound]`.
* **Boundary (prose only).** Mathlib has no rigid-analytic or Berkovich spaces, no Tate uniformization, no formal schemes and no skeleta. So these steps are written proofs only: the analytic and algebraic geometry (uniformization, rigid GAGA, the quotient \(E_q/M\cong E_{q^d}\) and its \(K\)-descent, retraction to the skeleton, and the semistable-model comparison). Lean checks only the group, field, real and topological statements that these steps reduce to. In the text, **[L: name]** marks a step backed by a Lean theorem.

**Notation.** \(v\) is the additive valuation, \(P=v(p)>0\) and \(Q=v(q)=2P\). Also \(d=|M|\), \(e=l/d\) (an integer, see §1(b)) and \(l=de\). The skeleton of \(E_a\) is \(\Gamma_a=\mathbb R/v(a)\mathbb Z\). The retraction sends \([u]\in E_a^{an}\) to \(v(u)\bmod v(a)\) (Gauss point \(\zeta_{0,|u|}\) of \(\mathbb G_m^{an}\)). Orientation: \(v\) increasing.

## 1. The three maps, constructed and identified

**(a) \(a:E_p\to E_q\), \(u\mapsto u^2\).** The formula is compatible with the lattices: \((p^nu)^2=(p^2)^nu^2=q^nu^2\) **[L: `a_lattice`]**. So \(u\mapsto u^2\) on \(\mathbb G_m^{an}\) descends to an analytic homomorphism \(E_p^{an}\to E_q^{an}\). Both curves are proper, so rigid GAGA makes this a morphism of algebraic curves. The formula commutes with \(\mathrm{Gal}(\bar K/K)\), and Tate's isomorphism \(E_a(L)=L^\*/a^{\mathbb Z}\) is functorial in algebraic extensions \(L/K\). Hence the morphism is defined over \(K\) and is a group homomorphism (it fixes the origin \([1]\)).
* Kernel: \(u^2\in q^{\mathbb Z}\iff u=\pm p^n\) **[L: `a_kernel`]**, so \(\ker a=\{\pm1\}\cong\mu_2\).
* Algebraic degree \(2\).

**(b) The subgroup \(M\) and \(b:E_q\to E_q/M\cong E_{q^d}\).**
* *What \(M\) is.* An element of \(M\) is a class \([z]\in E_q[l]\) represented by a unit, \(|z|=1\). From \(z^l=q^n\) and \(|z|=1\) we get \(n=0\) and \(z^l=1\) **[L: `unit_class_is_root`]**. Distinct roots of unity give distinct classes, because \(\mu_l\cap q^{\mathbb Z}=\{1\}\) **[L: `roots_inject`]**. So \(M\) is a finite subgroup of \(\bar K^\*\) inside \(\mu_l\).
* Any finite subgroup of \(\bar K^\*\) is cyclic. Hence \(d=|M|\) divides \(l\), and \(M=\mu_d\) as a subgroup of \(\bar K^\*\) **[L: `subgroup_eq_rootsOfUnity`]**.
* \(d=l\) is **not** assumed. It holds exactly when \(M\supseteq\mu_l\), i.e. when \(M\) is all of the root-of-unity part of \(E_q[l]\). \(M\) is never all of \(E_q[l]\cong(\mathbb Z/l)^2\) unless \(l=1\).
* \(\mu_d\) is stable under \(\mathrm{Gal}(\bar K/K)\), so \(M\) is a \(K\)-rational subgroup scheme. Its points need not be \(K\)-rational.
* *The map.* \(z\mapsto z^d\) is compatible with the lattices \(q^{\mathbb Z}\to(q^d)^{\mathbb Z}\) **[L: `b_lattice`]**. Modulo the target lattice its kernel is exactly \(\mu_d q^{\mathbb Z}/q^{\mathbb Z}=M\) **[L: `b_kernel`]**, and it is surjective on \(\bar K\)-points (\(d\)-th roots exist in \(\bar K\)).
* *Identification and descent.* As in (a), \(z\mapsto z^d\) defines a \(K\)-homomorphism \(\beta:E_q\to E_{q^d}\) with kernel the \(K\)-subgroup scheme \(M\). In characteristic 0, \(M\) is étale, and the quotient \(E_q\to E_q/M\) is the universal homomorphism killing \(M\). So \(\beta\) factors uniquely as \(E_q\to E_q/M\xrightarrow{\bar\beta}E_{q^d}\). Here \(\bar\beta\) is a homomorphism of degree \(\deg\beta/|M|=d/d=1\) and is separable, so it is an isomorphism over \(K\). It is the **unique** isomorphism compatible with the two projections. Only after this identification do we write \(b\) for \(\beta\).
* Algebraic degree of \(b\): \(d\).

**(c) \(c:E_{q^d}\to E_q\), \(t\mapsto t^e\).** The lattice \((q^d)^n\) is sent to \(q^{ln}\in q^{\mathbb Z}\) **[L: `c_lattice`]**. Also \(c\circ b=[l]\) on representatives, since \((z^d)^e=z^l\) **[L: `cb_eq_mul_l`]**, and \(c\) is a \(K\)-homomorphism.
* \(\ker c=E_q[l]/M\), of order \(l^2/d\).
* Split by skeleton and phase: \(t^e\in q^{\mathbb Z}\) forces \(e\,v(t)\in Q\mathbb Z\). So kernel points sit at the \(de=l\) skeleton positions \((Q/e)\mathbb Z/(dQ)\mathbb Z\). Over each position there are \(e\) phases (cosets of \(\mu_e\)), giving \(l\cdot e=l^2/d\) in total.
* Composite: \(c\circ b\circ a:u\mapsto u^{2l}\) **[L: `composite_formula`]**.

**Algebraic degrees.** \(\deg a=2\), \(\deg b=d\), \(\deg c=l^2/d\), so \(\deg(cba)=2l^2\).

## 2. Item 1: oriented skeleton maps, slopes, circumferences, winding degrees

\(u\mapsto u^k\) sends \(\zeta_{0,r}\) to \(\zeta_{0,r^k}\), so the skeleton map is \(s\mapsto ks\). The lift descends exactly when slope × source circumference \(\in\) target circumference \(\cdot\mathbb Z\). One upstairs turn then becomes \(n\) downstairs turns, where \(n\) is the winding degree **[L: `descends_of_winding`]**.

| map | analytic slope | source → target circumference | circumference ratio (target/source) | winding degree | algebraic degree |
|---|---|---|---|---|---|
| \(a\) | \(2\) | \(P\to 2P\) | \(2\) | **1** [L: `winding_a`] | 2 |
| \(b\) | \(d\) | \(2P\to 2dP\) | \(d\) | **1** [L: `winding_b`] | \(d\) |
| \(c\) | \(e=l/d\) | \(2dP\to 2P\) | \(1/d\) | **\(l\)** [L: `winding_c`] | \(l^2/d\) |
| \(b\circ a\) | \(2d\) | \(P\to 2dP\) | \(2d\) | **1** [L: `winding_ba`] | \(2d\) |
| \(c\circ b\circ a\) | \(2l\) | \(P\to 2P\) | \(2\) | **\(l\)** [L: `winding_cba`] | \(2l^2\) |

So \(b\) and \(b\circ a\) have winding degree \(1\) for every \(d\), and \(c\) has winding degree \(l\) for every \(d\).

The slope is not the winding degree, and neither is the algebraic degree. Algebraic degree = winding degree × the number of kernel phases on the unit-circle fibre: \(2=1\cdot2\), \(d=1\cdot d\), and \(l^2/d=l\cdot e\).

If one orientation is reversed, the winding degree changes sign **[L: `winding_neg`]**. With both circles oriented by increasing valuation, every slope is positive and the sign is \(+\).

## 3. Item 2: the entire pullback of the universal cover along the skeleton of \(c\)

\(\pi:\mathbb R\to\mathbb R/Q\mathbb Z\) has deck generator \(\tau(x)=x+Q\). The skeleton of \(c\) is \(\Gamma_{q^d}=\mathbb R/dQ\mathbb Z\to\Gamma_q\), \(s\mapsto es\).
* Pulling back along the composite \(\mathbb R\to\Gamma_{q^d}\to\Gamma_q\) gives \(\tilde P=\{(s,x):x\equiv es \bmod Q\}\).
* The pullback over \(\Gamma_{q^d}\) is \(\tilde P/\langle\sigma\rangle\), where \(\sigma(s,x)=(s+dQ,x)\) is one turn of the \(E_{q^d}\) circle.

Results:
1. \(\tilde P=\bigsqcup_{n\in\mathbb Z}S_n\) with sheets \(S_n=\{x=es+nQ\}\) **[L: `pullbackSet_eq_iUnion`, `sheet_label_unique`]**. Each sheet is connected **[L: `sheet_isConnected`]**, and the connected components of \(\tilde P\) are exactly the sheets **[L: `connectedComponentIn_eq_sheet`]**.
2. \(\tau:S_n\to S_{n+1}\) **[L: `tau_sheet`]** and \(\sigma:S_n\to S_{n-l}\) **[L: `srcDeck_sheet`]**.
3. **Components of the pullback over \(\Gamma_{q^d}\): exactly \(l\) of them, \(P_j\) with \(j\in\mathbb Z/l\).** Here \(P_j\) is the image of \(\bigcup_{n\equiv j}S_n\). Two sheets are identified by \(\langle\sigma\rangle\) iff their labels agree mod \(l\) **[L: `compLabel`, `compLabel_srcDeck`, `same_component_iff`]**.
   * Each \(P_j\cong S_j\cong\mathbb R\) is a connected (universal) cover of \(\Gamma_{q^d}\).
   * The step "components of the quotient = \(\sigma\)-orbits of components of \(\tilde P\)" uses that \(\langle\sigma\rangle\) acts freely and properly discontinuously. It is stated here in prose; Lean checks the combinatorial content.
4. **Original deck action.** \(\tau\) permutes the components cyclically, \(P_j\to P_{j+1}\) **[L: `compLabel_tau`, `tau_transitive`]**. The stabiliser of every component is \(l\mathbb Z=\langle\tau^l\rangle\) **[L: `tau_pow_stabilizes_iff`]**. On \(P_j\cong\mathbb R\) (coordinate \(s\)), \(\tau^l\) acts as \(s\mapsto s+dQ\), which is one turn of the source circle.
5. **Monodromy.** The lift of the positive generator of \(\pi_1(\Gamma_{q^d})\) starting at \((0,0)\in S_0\) is \(t\mapsto(t\,dQ,\,t\,lQ)\). It ends at \(\sigma(\tau^l(0,0))\) **[L: `monodromy_endpoint`]**. So the monodromy image in the original deck \(\mathbb Z\) is \(l\mathbb Z\).
6. **Marked lift.** The fibre of \(\tilde P\) over the source base point \(s=0\) is \(\{(0,nQ)\}\), and \((0,nQ)\in S_n\) **[L: `fibre_over_base`]**.
   * Analytically, the \(\mathbb Z\)-torsor of the uniformization over the base point \(c(b(a(u_\*)))=[u_\*^{2l}]\in E_q\) is \(\{q^nu_\*^{2l}\}\). Retraction sends \(q^nu_\*^{2l}\mapsto nQ\), \(\tau\)-equivariantly, so this is a bijection onto \(\pi^{-1}(0)\).
   * The marking takes the representative \(u_\*^{2l}\) itself (\(n=0\)). This selects \(P_0\). The other points \(q^nu_\*^{2l}\) lie on \(P_{n\bmod l}\). All are kept, and \(\tau\) moves between them.
7. **Normalized character.** The pullback character \(\chi:\pi_1(\Gamma_{q^d},0)=\mathbb Z\to\mathrm{Deck}(\pi)=\mathbb Z\) is \(1\mapsto l\). With orientations fixed, \(\chi=l\cdot\chi_{\text{orig}}\circ(\text{identification})\).
   * The deck group of the selected component is \(l\mathbb Z\). Normalizing it by \(\tau^l\mapsto1\) gives the native character, which is an isomorphism onto \(\mathbb Z\).
   * Because \(\mathrm{Deck}=\mathbb Z\) is abelian, using \(P_j\) instead of \(P_0\) (marked lift moved by \(\tau^j\)) gives the same character.
   * If an orientation is not fixed, the character is \(\varepsilon l\) with \(\varepsilon=\pm1\) **[L: `winding_neg`]**. \(\varepsilon=+1\) exactly when both circles are oriented by increasing valuation.

## 4. Item 3: the lift from the universal skeleton cover of \(E_p\)

The universal cover of \(\Gamma_p\) is \(\mathbb R\), with native generator \(\sigma_p(\varsigma)=\varsigma+P\). The skeleton of \(b\circ a\) has slope \(2d\), so the lift is \(\varsigma\mapsto(2d\varsigma,\,2l\varsigma)\in\tilde P\).
* It lands in \(S_0\), i.e. in the selected component \(P_0\) **[L: `lift_mem_sheet0`]**.
* **One turn of the native circle is \(\sigma\circ\tau^l\)** **[L: `lift_turn`]**: one turn of the \(E_{q^d}\) circle together with the original deck translation \(\tau^l\) (translation by \(l\,v(q)\)).
* The multiplier comes from the map and lattice formulas, not from a period read off \(q=p^2\). Analytically, \(u\mapsto u^{2l}\) sends the native lattice generator \(p\) to \(p^{2l}=(p^2)^l=q^l\) **[L: `composite_lattice`]**. On skeleta: slope \(2l\) × circumference \(P\) \(=l\cdot Q\) **[L: `native_character`]**.

**The common marking \(u_\*\).** Write \(u_\*\in K\), \(|u_\*|=1\), \(u_\*^{2l}\notin q^{\mathbb Z}\).
* *Valuation part.* Every image \(u_\*^2,u_\*^{2d},u_\*^{2l}\) has norm 1 **[L: `marked_images_norm`]**, so every skeleton coordinate is \(0\).
* *Phase part.* For \(|u_\*|=1\), \(u_\*^{2l}\notin q^{\mathbb Z}\) is equivalent to \(u_\*^{2l}\ne1\) **[L: `marked_condition`]**. So the base point is not the origin.
* *One chain of representatives.* The deck-torsor fibres are marked by a single chain \(u_\*\mapsto u_\*^2\mapsto u_\*^{2d}\mapsto u_\*^{2l}\) in \(\mathbb G_m(K)\), all at sheet 0. No fresh origin is chosen at any level.
* *Changing the representative.* Replacing \(u_\*\) by \(p^nu_\*\) moves the native sheet by \(n\) and the original sheet by \(ln\), staying inside \(P_0\).
* *Phases are kept, not erased.* Replacing \(u_\*\) by \(\zeta u_\*\) with \(\zeta^{2l}=1\) leaves the base point unchanged but changes the source and native points. The phase is part of the data even though it is invisible on the skeleton.
* *Caveat.* The **reduction** of \(u_\*^{2l}\) can equal the reduction of \(1\) even though \(u_\*^{2l}\ne1\). This affects any base fibre defined by reducing to the special fibre (§5).

## 5. Item 4: what the semistable-model comparison must construct (not assumed)

The original deck character is defined from a specific split-multiplicative model \(\mathfrak E\) of \(E_q\) and its \(\mathbb Z\)-cover. The special fibre has two components \(C^0,C^1\) meeting at two nodes. The \(\mathbb Z\)-cover \(\tilde{\mathfrak E}_s\) is obtained by gluing copies, with base point sheet 0. To transport §§3–4 to this torsor, the following diagram must be **built**. The vertical arrows are the covering maps.
\[\begin{array}{ccccccc}
|\tilde\Gamma(\mathfrak E^\natural_s)| & \xrightarrow{\ \tilde\iota'\ } & \mathbb R & \xrightarrow{\ s\mapsto es\ } & \mathbb R & \xleftarrow{\ \tilde\iota\ } & |\tilde\Gamma(\mathfrak E_s)|=\tilde{\mathfrak E}_s\text{-graph}\\
\downarrow&&\downarrow&&\downarrow\pi&&\downarrow\\
|\Gamma(\mathfrak E^\natural_s)| & \xrightarrow{\ \iota'\ } & \Gamma_{q^d} & \xrightarrow{\ \Gamma(c)\ } & \Gamma_q & \xleftarrow{\ \iota\ } & |\Gamma(\mathfrak E_s)|
\end{array}\]

**Data and morphisms to construct.**
1. **\(\iota\) for the original model.** The homeomorphism from the metric dual graph of \(\mathfrak E_s\) onto \(\Gamma_q\) given by retraction. Vertices go to the Shilov points of \(C^0,C^1\); the edge of a node \(xy=a\) goes to the annulus of thickness \(v(a)\). It must be checked in the model's actual charts that:
   * both node thicknesses are \(v(p)\) (total \(2P=Q\));
   * \(C^0\) is the component through the reduction of the unit circle \(|u|=1\).
2. **Orientation.** At each node, decide which branch is "\(x\)". The order \(C^0\to C^1\to C^0\) along the cover must match increasing valuation. Otherwise \(\varepsilon=-1\) in §3(7).
3. **\(\tilde\iota\): a \(\mathbb Z\)-equivariant isomorphism of covering spaces.** Glued-copies cover → \(\pi\). It must send the original deck generator (shift by one full turn, i.e. two components) to \(\tau:x\mapsto x+Q\), not to \(\tau^{-1}\). It must send the sheet-0 copy of \(C^0\) to the sheet containing \(0\).
   * Such a lift is unique once the base points match, because \(\mathbb R\) is simply connected and \(\iota\) is a homeomorphism.
   * The base fibre must be specified as a point of \(\tilde{\mathfrak E}_s\) (or of its realization). The reduction caveat of §4 then decides whether "the fibre over \(u_\*^{2l}\)" and "the fibre over the origin" are the same reduction point.
4. **Native side (only if the native torsor is model-defined).** A model \(\mathfrak E^\natural\) of \(E_{q^d}\) (or of \(E_p\)) with the same data \(\iota',\tilde\iota'\), and a morphism of models \(\Phi\) extending \(c\) (or \(c\circ b\circ a\)). Then \(\Gamma(c)\circ\iota'=\iota\circ|\Phi_s|\) by functoriality of retraction.
   * If \(\Phi\) is finite, then \(V'=c^{-1}(V)\). The vertex set then includes \(c^{-1}(\{0,P\})=(P/e)\mathbb Z/dQ\mathbb Z\).
   * With split nodes \(xy=a\), \(a\in O_K\), this needs \(P/e\in v(K^\*)\).
   * **Explicit obstruction:** take \(K=\mathbb Q_3\), \(p=3\) (\(P=1\)) and \(e=2\). Then \(1/2\notin v(\mathbb Q_3^\*)=\mathbb Z\). So no finite morphism of split strictly semistable \(O_K\)-models extends \(c\) with the original vertex set on the target. One must either base change to \(K(p^{1/e})\) or use non-split / quotient-singular models.
   * None of this is needed for the target-side transport: the pullback in §3 uses only \(\iota,\tilde\iota\) and the skeleton map \(\Gamma(c)\).

**Is a common refinement enough?** Yes. Suppose \(\mathfrak E\) and an auxiliary model \(\mathfrak E_{\rm aux}\) of the **same** curve \(E_q\) are dominated by a common admissible refinement \(\mathfrak E^\sharp\), via admissible blow-ups that are the identity on the generic fibre.
* Both blow-downs induce subdivisions of the metric dual graph that are compatible with the **same** retraction onto \(\Gamma_q\). Blowing up a node of thickness \(t\) inserts a chain whose edge lengths sum to \(t\).
* So they give \(\mathbb Z\)-equivariant homeomorphisms of the realizations of the \(\mathbb Z\)-covers. The deck torsors are identified without any isomorphism \(\mathfrak E\cong\mathfrak E_{\rm aux}\).
* Sheet 0 is carried along as long as the base fibre is tracked through the blow-down, for example as a point on a strict transform.
* Existence over \(O_K\): for split models, the vertices are Shilov points \(\zeta_{0,|a|}\) with \(a\in K^\*\). So the union of the two vertex sets has edge lengths in \(v(K^\*)\), and a common split semistable refinement exists over \(O_K\). If either model has tree components off the cycle, they contract and do not change \(\pi_1\).
* What a refinement does **not** provide is a comparison between models of **different** curves, or one to an auxiliary cyclic formal quotient that is not a model of \(E_q\). Such a comparison needs the explicit morphism \(\Phi\) in item 4.

## 6. Part 1 result and remaining obligations

**Result (derived; group, field, real and topological steps checked in Lean).**
* \(M=\mu_d\) with \(d\mid l\).
* Winding degrees: \(a\) and \(b\) and \(b\circ a\) have winding degree 1; \(c\) and \(c\circ b\circ a\) have winding degree \(l\); all independent of \(d\).
* The pullback of the universal \(\Gamma_q\)-cover along \(\Gamma(c)\) has exactly \(l\) components. They are permuted cyclically by the original deck generator, and each has stabiliser and monodromy image \(l\mathbb Z\).
* The marked lift above \(u_\*^{2l}\) selects \(P_0\). The native lift from \(E_p\) lands in \(P_0\), and one native turn corresponds to \(\tau^l\). The normalized character is \(1\mapsto l\), or \(\pm l\) if orientation is not fixed.

**Remaining obligations (not proved here):**
1. Construct \(\iota\) and \(\tilde\iota\) of §5(1–3) for the **actual** original Tate model of \(E_q\): its chart formulas, the node thicknesses \(v(p)\), the branch orientation, and the sheet-0 base fibre. Until this exists, nothing is claimed about the image of the original character.
2. If the native deck torsor is model-defined: build \(\mathfrak E^\natural\) and \(\Phi\), including the value-group condition \(P/e\in v(K^\*)\) or a base change.
3. Formalize the analytic inputs (Tate uniformization, GAGA, the quotient \(E_q/M\cong E_{q^d}\) with \(K\)-descent, retraction functoriality) and the covering-space step "components of \(\tilde P/\langle\sigma\rangle\) = \(\sigma\)-orbits of sheets". These are written proofs only.
4. Not claimed: that the theta-root TempObj is built, sheaf gluing, or a global tempered object.
