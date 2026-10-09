# Genus 3 / Parshin: one graph–Hodge mechanism for all stable boundary strata
## Iteration XXIV — 2026-10-08, independent algebraic audit

### 0. Target, scope and status

The original target is Parshin's 1990 arithmetic VBMY formulation, formula (10), for arithmetic genus-three curves **over number fields**. It includes finite singularity costs, an archimedean Faltings-delta cost, the discriminant of the base number field, and an additive constant. **It is not** the naive universal inequality `W < 3 D_node`. We do not restart the Soulé rank-two small-extension strategy: the project's v104/v105 audits have ruled out its claimed novelty and isolated the unresolved strict inhomogeneous norm saving.

This iteration does one precise step: package all 41 singular stable genus-three combinatorial types into a single explicit graph polynomial; identify its derivative with electrical resistance and with the cycle projections appearing in Faltings's analytic degeneration; then obtain the exact universal log-log coefficient of Faltings delta along a one-parameter smoothing. It does **not** produce a global arithmetic inequality.

**Proof status key**:
- **A (elementary proof below):** combinatorial/finite-dimensional claims; exact independent SymPy audit on all five trivalent types.
- **B (deduced using stated external analytic theorem):** the Hodge and Faltings-delta asymptotics. Their geometric/analytic producer is Faltings (2021), not a Lean theorem of the current repo.
- **C (open):** a scheme-level global Arakelov metric comparison, horizontal arithmetic lattice/Quillen metric identification and the one-sided global height inequality needed by Parshin.

### 1. The whole stable boundary is low-dimensional

Let `C_0` be a connected, singular, stable arithmetic-genus-3 curve with weighted dual graph `(Γ, (g_v))`, and `r=b_1(Γ)`. Then

\[
  3=\sum_v g_v+r, \qquad 0\le r\le3.
\]

In fact `g_v<=2` for all vertices. If one vertex had genus three, all other vertices would be genus zero and the graph would be a tree. A nontrivial finite tree has a rational leaf, contradicting stability; a one-vertex tree is smooth.

Any **maximally singular** stable genus-three curve has four three-pointed rational components and six nodes. Its graph is a connected trivalent multigraph with four vertices, allowing self-loops and parallel edges. Up to graph isomorphism there are **five**. Contracting any subset of their six edges (adding the rank of the contracted cycle subgraph to the genus of the resulting vertex) yields exactly **42** weighted stable graph isomorphism classes, including smooth, with the singular edge-number census

\[
(\#\text{graphs with }k=1,2,3,4,5,6\text{ nodes})=(2,5,9,12,8,5).
\]

The independent exact enumerator checks this census. This is a combinatorial exhaustive certificate and is not represented as a Lean theorem of the repository.

### 2. Residues of stable canonical forms = integral graph cycle space

Choose an orientation on each edge. The normalization sequence for the dualizing sheaf, combined with the residue theorem on each normalization component, gives the intrinsic vector-space sequence

\[
0\longrightarrow\bigoplus_vH^0(C_v,\omega_{C_v})
\longrightarrow H^0(C_0,\omega_{C_0})
\xrightarrow{\operatorname{Res}}H_1(\Gamma,\mathbf C)
\longrightarrow0.\tag{A}
\]

Here the last arrow records residues at the branches of nodes (opposite at the two branches). Exactness follows from the normalization exact sequence and componentwise residue theorem; lifting a cycle of residues follows from the residue theorem/Riemann–Roch existence of meromorphic differentials with specified simple-pole residues on each component. The dimension count is `sum g_v + r = 3`.

Let `E` be the edge set, `r=b_1(Γ)`, and let the rows of the integral `r × |E|` matrix `B` be a chosen **integral basis of `H_1(Γ,Z)`** expressed in oriented edges. For positive edge lengths `ℓ_e`, put

\[
Q_\Gamma(\ell)=B\,\mathrm{diag}(\ell_e)\,B^{\mathsf T},\qquad
P_\Gamma(\ell)=\det Q_\Gamma(\ell),\tag{B}
\]

and put `P=1` when `r=0`. An integral change of cycle basis conjugates `Q` by `U in GL_r(Z)`, so `P` is intrinsic.

**Proposition A1 (matrix-tree formula).**

\[
\boxed{P_\Gamma(\ell)=\sum_{T\text{ spanning tree}}\prod_{e\not\in T}\ell_e.}\tag{C}
\]

**Proof.** Apply Cauchy–Binet to `B diag(sqrt(ℓ))`. The maximal minors of an integer fundamental-cycle matrix are `0` or `±1`. The nonzero maximal minors correspond precisely to complements of spanning trees. Therefore `P` is a multiaffine, homogeneous polynomial of degree `r<=3` with nonnegative integer coefficients. A loop belongs to every cotree; a bridge belongs to none.

### 3. New uniform derivative and electrical response formulas

Let `b_e` be column `e` of `B`; define

\[
q_e(\ell)=\frac{\partial\log P_\Gamma}{\partial\log\ell_e}
=\ell_e\,b_e^{\mathsf T}Q_\Gamma^{-1}b_e, \tag{D}
\]

with all `q_e=0` when `r=0`. The exact projection matrix is

\[
\Pi=\operatorname{diag}(\sqrt\ell)\,B^{\mathsf T}Q^{-1}B\,\operatorname{diag}(\sqrt\ell),\qquad \Pi^2=\Pi=\Pi^{\mathsf T}.\tag{E}
\]

Thus `q_e=Π_{ee}`, hence

\[
\boxed{0\le q_e\le1,\quad\sum_eq_e=r\le3.}\tag{F}
\]

Give spanning trees probability proportional to `prod_(e notin T) ℓ_e`. Then `q_e = Prob(e notin T)`; it is the cotree-inclusion probability. The log-length Hessian is

\[
H_{ef}:=\frac{\partial^2\log P}{\partial\log\ell_e\,\partial\log\ell_f}
=\delta_{ef}q_e-\Pi_{ef}^2.\tag{G}
\]

Because `Π` is a projection,

\[
\boxed{H_{ef}\le0\ \ (e\ne f),\quad
\sum_fH_{ef}=0,\quad
z^{\mathsf T}Hz=\sum_{e<f}\Pi_{ef}^2(z_e-z_f)^2\ge0.}\tag{H}
\]

This is stronger than merely saying the graph-packet interaction can change sign. It identifies the exact *mutual suppression* of log-period weights under competition for a rank-`r` cycle space: increasing one length cannot increase the other edge inclusion weights. The Hessian is an ordinary weighted **Laplacian on the edge set**.

**Proposition A2 (resistance identity).** Denote by `R_e` the effective resistance between the endpoints of edge `e`, calculated in the *full* graph with edge resistances `ℓ` (for a loop, `R_e=0`). Then

\[
\boxed{q_e=1-\frac{R_e}{\ell_e}.}\tag{I}
\]

**Proof.** The classical weighted spanning tree probability of including `e` is `(1/ℓ_e) R_e`. The complement probability is exactly `q_e`. In particular a bridge has `q_e=0`, and a loop has `q_e=1`.

Let `F_{ab}(ℓ)` sum `prod_(e notin F) ℓ_e` over spanning two-forests whose distinct components separate vertices `a,b`. Then

\[
\boxed{R_{ab}(\ell)=F_{ab}(\ell)/P_\Gamma(\ell),}
\qquad \deg F_{ab}=r+1\le4.\tag{J}
\]

So period singularities and all vertex-to-vertex effective resistances share the *same* explicit denominator `PΓ`. This folds earlier graph Gram and electrical-network calculations into one object, without assuming genus-specific symmetries.

### 4. Uniform stability and plumbing-coordinate invariance

Differentiating in `log ℓ`, (F) gives the sharp universal estimate

\[
\boxed{\big|\log P_\Gamma(\ell')-\log P_\Gamma(\ell)\big|
\le r\,\max_e\big|\log(\ell'_e/\ell_e)\big|
\le3\max_e\big|\log(\ell'_e/\ell_e)\big|.}\tag{K}
\]

This statement holds for all positive lengths and all stable genus-three dual graphs, including arbitrarily imbalanced multiscale degenerations.

**Proposition A3 (coordinate-unit invariance).** Suppose local plumbing changes `t'_e=u_e(t)t_e` with `|log |u_e||<=C` in a fixed analytic neighborhood. Let `m=min_e ℓ_e` for all diverging node edges. For `m>C`,

\[
\boxed{|\log P_\Gamma(\ell')-\log P_\Gamma(\ell)|
\le \frac{rC}{m-C}\le\frac{3C}{m-C}\longrightarrow0.}\tag{L}
\]

**Proof.** `|ℓ'_e-ℓ_e|<=C`; along the additive straight segment, `ℓ_e>=m-C` and `∂logP/∂ℓ_e =q_e/ℓ_e`. By (F) the derivative in the direction `Δℓ` has absolute value at most `r C/(m-C)`. Integrate.

Thus the **subleading logarithmic-period counterterm is intrinsic modulo `o(1)` under all local unit changes of smoothing coordinates**. This is a real chart-gluing fact, albeit not a full Quillen metric isometry.

### 5. Faltings's actual degeneration formula: the analytic producer

For a semistable complex-analytic smoothing `C_t` with every node parameter `t_e->0` and `ℓ_e=-log|t_e|`, Faltings, *Arakelov geometry on degenerating curves*, J. reine angew. Math. **771** (2021), 65–84, Sections 4–7, establishes:

- the normalized period imaginary part has an unbounded graph block equal, up to bounded terms and the standard residue-period constant, to `QΓ(ℓ)`;
- the full Faltings delta has a graph-asymptotic up to a uniformly bounded remainder, with the term **`-6 log det(Y)`** (the sign was checked directly against the rendered page 83, since automated text extraction loses minus signs).

As a consequence, with the usual fixed Faltings normalization, one has

\[
\log\det\Im\Omega_t=\log P_\Gamma(\ell)+O(1),\tag{M}
\]

\[
\boxed{\delta_F(C_t)={\cal D}_\Gamma(\ell)-6\log P_\Gamma(\ell)+O(1).}\tag{N}
\]

For genus three, using Faltings's conventions for the canonical graph divisor `KΓ`, Green pairing `gΓ`, graph energy `c(Γ)` and weights `w_e`, the graph term is

\[
{\cal D}_\Gamma(\ell)=
 g_\Gamma(K_\Gamma,K_\Gamma)+8c(\Gamma)
 +\sum_e\ell_e+\frac29\sum_e\ell_e w_e^2.\tag{O}
\]

**Identification:** Faltings's graph projection weights are exactly `w_e=q_e` from (D): `w_e` is `ℓ_e` times the dual squared norm of edge coordinate on the cycle space for the length quadratic form. Using (I), the last term becomes

\[
\boxed{\frac29\sum_e \ell_e q_e^2
=\frac29\sum_e\frac{(\ell_e-R_e)^2}{\ell_e}.}\tag{P}
\]

All terms in `DΓ` are homogeneous of degree one in the length vector. In particular, (N) does **not** assert that the first-order metric-graph function has a fixed BMY-favorable sign.

### 6. Universal log-log coefficient for algebraic one-parameter smoothing

Let `z->0` parametrize a one-parameter semistable smoothing with each node `t_e(z)=u_e(z)z^{m_e}`, where `m_e` are positive integers and `u_e(0) != 0`; set `L=-log|z|`. Then

\[
\ell_e=m_eL+O(1),\quad
P_\Gamma(\ell)=L^r(P_\Gamma(m)+O(L^{-1})).
\]

Since `DΓ` is degree-one homogeneous and smooth for strictly positive `m`,

\[
\boxed{\delta_F(C_z)=L\,{\cal D}_\Gamma(m)-6r\log L+O(1),
\quad r=b_1(\Gamma)\in\{0,1,2,3\}.}\tag{Q}
\]

**Consequently the entire log-log coefficient in genus three belongs to the four-value list**

\[
\boxed{0,\,-6,\,-12,\,-18,}
\]

and depends only on the graph first Betti number, not the graph topology or individual node multiplicities. For example, a one-loop irreducible genus-three degeneration has the familiar `11L/9-6log L+O(1)` after normalizing node length to `L`; an equal-rate `K4` boundary has log-log term `-18log L`. Separating trees have no log-log term.

For genuinely multiscale (not one fixed algebraic arc) paths with `ℓ_e=L^{a_e}`, `a_e>=0`, positivity of coefficients in (C) gives the exact tropical limit

\[
\boxed{\lim_{L\to\infty}\frac{\log P_\Gamma(L^{a_e})}{\log L}
=\max_{T\text{ spanning tree}}\sum_{e\notin T}a_e.}\tag{R}
\]

Thus even unrestricted relative degeneration scales have a finite matroidal phase diagram, without classifying 41 Green functions separately. Note that these paths are **not** generally holomorphic algebraic one-parameter families.

### 7. What this achieves—and what it does not

**Closed at the elementary/graph level:** one polynomial `P` gives cycle Gram, weighted tree probabilities, electrical resistances, coordinate changes, convexity, edge interactions and universal rank bounds; five maximal graphs generate all 41 singular weighted graph types. The exact local algebra needs no hypotheses from Soulé's extension work.

**Derived from external analytic geometry, not formalized end-to-end in Lean:** Faltings's period and delta expansions give (M)–(Q) for actual complex stable degenerations. The GitHub repo now has actual Dolbeault closed range, resolvent, compact spectrum and the patch L2 infrastructure, but has not instantiated full semistable degeneration period comparison and Quillen delta normalization for arbitrary genus-three curves.

**Still open for Parshin's formula (10):** no relation has been proved that controls the global metrized Hodge determinant or `W` from the *sum over all places* of stable boundaries, archimedean deltas and `log|D_K|`. Neither a graph theorem, nor the algebraic Picard line identity, nor completion of local analytic foundations supplies the missing one-sided arithmetic inequality. The v81 arithmetic dimension-monotonicity wall and v104/v105 Soulé strict-norm wall remain valid.

### 8. Highest-value next theorem (independent of Parshin inequality)

Rather than generating another quartic example, construct **a genuine integral/analytic specialization adapter** for the universal graph packet:

1. For the actual stable family, identify the residue exact sequence (A) with the limiting analytic and integral Hodge lattices, including the oriented integral cycle basis and node smoothing thicknesses.
2. Prove the graph-counterterm transformation law (L) and compatible gluing across the five maximal boundary charts; keep the primary one-homogeneous graph Green/metric term rather than replacing it by a spurious scalar.
3. Construct the full metrized Mumford/Deligne/Quillen comparison on this actual family, **including** finite lattice indices, normalizations and base different. Obtain a non-tautological upper-height estimate or explicitly report that there is none.

**Acceptance condition for the next conceptual iteration:** a new mathematical statement controlling either the primary graph energy together with all metric corrections or a genuine number-field arithmetic positivity term, not an additional equality expressing `W` in new variables.

### 9. References and independent verification

- A. N. Parshin, *On the application of ramified coverings in the theory of Diophantine equations*, Math. USSR Sb. 66 (1990), pp. 249–264, pp. 251–253 especially formula (10).
- G. Faltings, *Arakelov geometry on degenerating curves*, J. reine angew. Math. 771 (2021), pp. 65–84; §4 period residues, §7 Theorem 7 (especially printed p. 83, with minus sign `-6 log det Y`).
- Project GitHub: `docs/Parshin/Genus3FromExamples/STATUS.md`, `Genus3MixedGraph/STATUS.md`, `HORIKAWA_DEFECT.md`, `PRYM_KERNEL_BLOCKERS.md`, `docs/GENUS3_ITERATION20_21_2026-10-08.md`, and the new Archimedean resolver report in `main`.
- Earlier user-authored research audits: Parshin transfer gap v81, Soulé antecedent v104, node coset/theta wall v105.
- `verify_graph_hodge.py`: constructs five maximal graphs from first principles, exhaustively contracts subsets to recover all 42 graph classes, verifies all five cotree/Gram polynomial identities, resistances via spanning two-forests and grounded Laplacians, derivative-Hessian relations, edge contraction rules and tropical slopes using exact SymPy expressions. Its checks are **finite algebraic**, not substitutes for Faltings's analytic theorem or global arithmetic BMY.
