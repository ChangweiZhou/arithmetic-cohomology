# Gate A residual round 2 — Part 1: original cover / formal / graph comparison

Kernel: `RequestProject/Round2Cover.lean`, namespace `GateAKernels.Round2.Cover`. It reuses
`GateAKernels.TateDeckBinding` (lattice formulas `a_lattice`, `b_lattice`, `c_lattice`,
`composite_formula`, kernels `a_kernel`, `b_kernel`, `marked_condition`, `marked_images_norm`,
`subgroup_eq_rootsOfUnity`) and `EllipticCoverBridge` (lift group, fixed field, genus count). None of
these were changed.

## Versions, build, hash, axioms
* Lean 4.28.0, Mathlib `v4.28.0` (commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`). **Not** checked
  under Lean 4.32.
* `lake build RequestProject.Round2Cover` completes with no errors or warnings. No
  `sorry`/`admit`/`axiom`/`unsafe`.
* SHA256 `f23555054ba8abf8c36ac9d999cdb790ffe77193897e8a26b566f9465433826f`.
* Axioms: only `propext`, `Classical.choice`, `Quot.sound`, or a subset.

Legend: **[checked]** kernel, **[written]** mathematics here, **[open]** not done.

Notation:
* \(v\) is the normalized valuation of \(K\), \(e=v(p_0)\ge1\), \(q=p_0^2\).
* \(M\subseteq E_q[\ell]\) is a \(K\)-rational subgroup of root-of-unity classes. By
  `subgroup_eq_rootsOfUnity` [checked earlier], \(M=\mu_d\) with \(d=|M|\mid\ell\). Since \(\ell\) is prime,
  \(d\in\{1,\ell\}\); \(d=\ell\) is not assumed.
* \(m=\ell/d\).

## 1. The algebraic diagram and the specific embedding
**Diagram [checked lattice/kernels].**
* \(a:E_{p_0}\to E_q\), \(u\mapsto u^2\);
* \(b:E_q\to E_{q^d}\), \(z\mapsto z^d\);
* \(c:E_{q^d}\to E_q\), \(t\mapsto t^m\).

All three respect the lattices (`a_lattice`, `b_lattice`, `c_lattice`). We have \(c\circ b=[\ell]\) and
\(c\circ b\circ a:u\mapsto u^{2\ell}\) (`composite_formula`).

**Quotient identification and descent [written].**
* \(\ker b=\mu_dq^{\mathbb Z}/q^{\mathbb Z}=M\) (`b_kernel`). So \(b\) is the quotient by \(M\), and
  \(E_q/M=E_{q^d}\).
* \(M\) is \(\mathrm{Gal}(\bar K/K)\)-stable, so the quotient is defined over \(K\). It is the Tate curve with
  the \(K\)-rational parameter \(q^d\).
* In the generic construction, \([\ell]Q=G\) and \(L=K(x(Q),y(Q))=K(E_q)\) (coordinate \(z\), \(Q\leftrightarrow z\)).
* \(M\) acts on \(L\) by translation \(z\mapsto\zeta z\). Then \(F=L^M\) contains
  \(K(X_{q^d}(z^d),Y_{q^d}(z^d))=b^*K(E_{q^d})\), which has index \(\deg b=d\) in \(L\). Galois theory
  (\(|M|=d\)) gives equality, \(F=b^*K(E_{q^d})\). Also `fixedField_liftGroup` in `EllipticCoverBridge`.
* \(G=c(b(z))=z^\ell\), so \(x(G),y(G)=X_q(t^m),Y_q(t^m)\) with \(t=z^d\).
* The **given** embedding \(F\hookrightarrow K(C)\), \(C=E_{p_0}\), is \(z=u^2\), \(t=z^d\), so \(t=u^{2d}\). It is
  exactly \((b\circ a)^*\), and on the marked coordinates it sends \(x(G),y(G)\mapsto X_q(u^{2\ell}),Y_q(u^{2\ell})\).
  Two embeddings that agree on the generators \(X_{q^d}(t),Y_{q^d}(t)\) of \(F\) agree. So this is the diagram
  map, not a fresh isomorphic field.

**The cover \(B/R\) [written; checked kernel].**
* \(R\) is the integral closure of \(K[x(G)]\) in \(F\). Since \(x(G)=x\circ c\), we get
  \(R=\mathcal O\big(E_{q^d}\setminus c^{-1}(O)\big)\), where \(c^{-1}(O)=\ker c\) is finite. This uses the
  standard fact: for a finite morphism of smooth projective curves \(f:X\to Y\) and an affine open
  \(V\subseteq Y\), \(f^{-1}V\) is affine and \(\mathcal O(f^{-1}V)\) is the integral closure of \(\mathcal O(V)\) in
  \(K(X)\). \(R\) is **not** the whole affine curve ring.
* \(B\), the integral closure of \(R\) in \(K(C)\) along the given embedding, is
  \(\mathcal O\big(C\setminus\ker(c b a)\big)\). \(\operatorname{Spec}B\to\operatorname{Spec}R\) is the restriction
  of the isogeny \(b\circ a:u\mapsto u^{2d}\) (`ba_formula`).
* It is finite, of degree \(2d\), and étale: a separable isogeny in characteristic 0. It is a torsor under
  the finite étale group scheme \(\ker(b\circ a)=\mu_{2d}p_0^{\mathbb Z}/p_0^{\mathbb Z}\) (`ba_kernel` [checked]),
  acting by \(u\mapsto\xi u\).
* Over \(\bar K\) the deck group is \(\mu_{2d}\). Over \(K\) it is the group scheme, constant only if
  \(\mu_{2d}\subseteq K\).

**Marked fibre [checked].**
* \(u_*\) has \(\|u_*\|=1\) and \(u_*^{2\ell}\notin q^{\mathbb Z}\); equivalently \(u_*^{2\ell}\neq1\)
  (`marked_condition`).
* The fibre of \(B/R\) through \(u_*\) is \(\{\xi u_*:\xi\in\mu_{2d}\}\). Every point has norm 1
  (`marked_fibre_sheet0`), so the whole fibre lies over vertex \(0\) of sheet \(0\).
* The phase of \(u_*\) is kept; no point is replaced by \(1\). If \(u_*^2=-1\), the image \(z_*=u_*^2\) is the
  nonzero 2-torsion point.

## 2. The original split model and its universal graph cover
**[written]** The original split model of \(E_q\) is Mumford's quotient of the formal model of
\(\mathbb G_m^{an}\) built from the charts
\[U_n=\operatorname{Spf}\mathcal O_K\{x_n,y_n\}/(x_ny_n-p_0),\qquad y_n=x_{n+1}^{-1},\]
with \(x_n=p_0^{-n}w\) for the coordinate \(w\) of \(\mathbb G_m\). The group \(q^{\mathbb Z}\) acts by \(x_n\mapsto x_{n+2}\).

Its special fibre has two rational components \(C_0,C_1\), at valuation positions \(0\) and \(e\), meeting in
**two** nodes. The nodes are the images of the edges \([0,e]\) and \([e,2e]\), each of thickness \(e\). They
are oriented by increasing valuation; both branches are kept.

The infinite graph cover glues copies \(\tilde C_n\), \(n\in\mathbb Z\) (component \(n\) at position \(ne\)), along
edges \([ne,(n+1)e]\). The deck generator \(T\) (the \(q\)-shift) is \(n\mapsto n+2\). Sheet 0 is the copy
containing \(\tilde C_0\), the fundamental domain \([0,2e)\).

**Comparison with the Tate universal skeleton cover [written].** The skeleton of \(\mathbb G_m^{an}\) is
\(\mathbb R\), via \(w\mapsto v(w)\). The universal skeleton cover of \(E_q\) is \(\mathbb R\to\mathbb R/2e\mathbb Z\). The map
\(|\text{chain}|\to\mathbb R\), \(\tilde C_n\mapsto ne\), affine on edges, has these properties:
* it is an isometry of metric graphs;
* it intertwines \(T\) with translation by \(v(q)=2e\);
* it commutes with the covering maps.

The vertex set \(e\mathbb Z\) is the common admissible refinement: the original model already realizes the
Tate skeleton.

**Lifted maps [written].** On universal skeleta, \(\tilde a(s)=2s\), \(\tilde b(s)=ds\), \(\tilde c(s)=ms\). Each
is the unique lift fixing the base point \(0\), which is the position of \(u_*\) and of all its images
(`marked_images_norm`). Each intertwines the deck groups by the lattice formulas.

## 3. Model maps and the value-group condition
**Refinements [written; arithmetic checked].** For a finite morphism of semistable models, the source
vertex set is the preimage of the target vertex set. Starting from the original model of the final
\(E_q\) (vertices \(e\mathbb Z\)):

| curve | vertices (positions) | vertices per period |
|---|---|---|
| \(E_{q^d}\) | \(\tfrac em\mathbb Z\) | \(2dm=2\ell\) |
| first \(E_q\) | \(\tfrac e\ell\mathbb Z\) | \(2\ell\) |
| \(C=E_{p_0}\) | \(\tfrac{e}{2\ell}\mathbb Z\) | \(2\ell\) |

In these refined indices **all three vertex maps are the identity on \(\mathbb Z\)**. The degrees appear as
edge stretch factors \(2,d,m\) for \(a,b,c\), and as the \(\ell\)-to-\(1\) reduction \(\mathbb Z/2\ell\to\mathbb Z/2\) for \(c\).
This is harmonic: \(\deg c=\ell m\).

**Obstruction and fix [checked arithmetic].**
* `vertex_integral_iff`: positions \(j\,e/n\) are all integral, i.e. vertices of a semistable model over
  \(\mathcal O_K\), iff \(n\mid e\).
* So a finite model map for \(c\) into the original two-component model exists over \(\mathcal O_K\) iff
  \(m\mid v(p_0)\). This always holds when \(d=\ell\).
* For the whole tower, \(b\) needs \(\ell\mid e\) and \(a\) needs \(2\ell\mid e\).
* If \(m\nmid e\), the valuation at position \(e/m\) on \(K(E_{q^d})\) has ramification index
  \(m/\gcd(m,e)>1\) over \(K\). Its component on any normal \(\mathcal O_K\)-model has multiplicity \(>1\). So **no**
  semistable (reduced) model morphism exists over the original DVR, and none is asserted.
* `ramification_suffices`: after the totally ramified base extension
  \(K'=K(\pi^{1/f})\), \(f=n/\gcd(n,e)\), the condition holds. For \(c\) alone, \(n=m\); for the full tower,
  \(n=2\ell\).

**Explicit descent [written].** Let \(K''\) be the Galois closure of \(K'\). \(\mathrm{Gal}(K''/K)\) acts on the
\(\mathcal O_{K''}\)-models through the base. It fixes the skeleton pointwise, since valuations are Galois
invariant, so it acts **trivially** on the dual graphs, the deck action and the sheets. All graph-level
statements below therefore descend verbatim to \(K\). The models descend only as normal,
non-semistable \(\mathcal O_K\)-models (quotients by \(\mathrm{Gal}(K''/K)\)) with multiplicity-\(f\) components.

## 4. The ENTIRE pullback of the original chain cover along \(c\) [checked]
Source graph \(\mathbb Z/2\ell\) (refined \(E_{q^d}\)); target graph \(\mathbb Z/2\) (the original two components). The
pullback of the original universal chain \(\mathbb Z\to\mathbb Z/2\) is as follows.
* Vertices \(\{(a,n)\in\mathbb Z/2\ell\times\mathbb Z: \bar a=\bar n\in\mathbb Z/2\}\) (`InPB`, via the reduction
  `red`). Edges \((a,n)\!-\!(a{+}1,n{+}1)\) (`Adj`); `inPB_adj` shows they stay in the pullback.
* **Components:** `connected_iff`: two vertices are connected iff
  \(\kappa=n-a\in\mathbb Z/2\ell\) agrees. `kappa_even`: \(\kappa\) is even. `evenEquiv`: the even classes are
  in bijection with \(\mathbb Z/\ell\). So there are **exactly \(\ell\) components**, and none is discarded.
* **Each component is a bi-infinite chain** (`component_equiv_chain`): \((a,n)\mapsto n\) is a bijection onto
  the original chain \(\mathbb Z\). There is no identification with a finite cyclic model.
* **Original deck permutation:** `deck_kappa`: \(T^k\) adds \(2k\) to \(\kappa\). `deck_transitive`: transitive
  on components. `deck_stabilizer_iff`: \(T^k\) stabilizes a component iff \(\ell\mid k\). The stabilizer
  \(\langle T^\ell\rangle\) is the image of the source lattice \(q^d\), since
  \(c(q^dt)=q^{dm}c(t)=q^\ell c(t)\) (`c_lattice`).
* **Sheet 0:** `sheet0`: the marked vertex \((0,0)\) (position of \(u_*\)) lies on the component \(\kappa=0\).

Pulling back further along \(b\circ a\) changes nothing combinatorially: these maps are identities in
refined indices. The extra degree \(2d\) lives in the finite étale torsor of §1, so the marked fibre and
its \(\mu_{2d}\)-conjugates all sit over vertex \(0\).

Transport through the comparison of §2 is the identity on vertex labels: \(\tilde C_n\leftrightarrow\) position
\(ne\). So the computation is literally about the original chain.

## 5. What is now proved, and what Part 3 still needs
**Proved:**
* [checked] Lattice compatibilities and the kernels of \(a\), \(b\), \(b\circ a\).
* [checked] Marked-fibre position.
* [checked] Value-group criterion and minimal ramification.
* [checked] The complete component/deck/stabilizer/sheet-0 structure of the pullback of the original
  chain cover along \(c\).
* [written] The identification of \(B\) as the coordinate ring of \(C\setminus\ker(cba)\), with
  \(\operatorname{Spec}B\to\operatorname{Spec}R\) the \(\mu_{2d}\)-torsor given by \(b\circ a\) along the given
  embedding.
* [written] The isometric comparison of the original chain with the Tate skeleton; the lifted maps;
  descent of the graph data.

**Not proved / open:**
* No formal-scheme or model-level construction is done in Lean. Mumford's construction, the
  normalization identity and étaleness are written only.
* The original tempered fundamental group and its fibre functor are not constructed. The deck torsor is
  described on graph and finite-étale levels only.
* **Needed by Part 3:** a *graded root-cover comparison*. That is, an identification of the level-\(N\)
  formal chain covers \(Y_N\to Y_1\) (\(x_1=x_N^N\)) and their degree-one eigensheaves with the genuine
  covers of the original curve, compatible with sheet 0, \(u_*\), the frames \(\beta\), and the doubled line
  \(L_N=T_N^2\). It must also identify \(\tau_1\) with the original theta section.

This is not claimed. No sheaf gluing, global tempered object or hJoint is claimed.
