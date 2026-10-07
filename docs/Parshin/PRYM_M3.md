# Prym multiplication over genus-three moduli

This iteration studies smooth genus-three curves and their stable boundary.
Its scope is the multiplication map and its geometric image. No global height
inequality or distant arithmetic conjecture is pursued.

Public Lean entry: `RequestProject.Parshin.PrymM3`.
Namespace: `ArithCoh.Parshin.PrymM3`.

**Result of the geometric analysis.** Over an algebraically closed field of
characteristic zero, the ordinary full Prym multiplication map is surjective
for every compact-type stable genus-three curve, and for every irreducible
one-node genus-three curve with smooth normalization. This includes every
smooth genus-three curve and every stable curve with at most one node.
The proofs below construct actual sections; they are paper-level deductions
using standard curve geometry. Lean certifies the finite incidence argument,
concrete six-column certificates, matching-space coordinates, and their
adapters to supplied multiplication maps. It does **not** construct curves,
line bundles, theta characteristics, or the universal moduli-stack map.

## The object and its dimensions

For a connected stable curve $C$ and an invertible nontrivial multidegree-zero
root $(\eta,\beta)$, where $\beta:\eta^{\otimes2}\simeq\mathcal O_C$, set

\[
\mu_\eta:\operatorname{Sym}^2 H^0(C,\omega_C\otimes\eta)
 \longrightarrow H^0(C,\omega_C^2),\qquad
 s\cdot t\longmapsto\beta(st).
\]

The **ordinary packet** is the direct sum over nonzero
$\operatorname{Pic}^0(C)[2]$. Its image is independent of root
trivializations and source bases. A chosen root trivialization is needed to
write each map literally; replacing it by a nonzero scalar preserves its
image. Equivalently, use the anti-invariant Hodge space of the associated
étale double cover. The deck sign disappears on its symmetric square.

For any such nontrivial root, $h^0(\eta)=0$: a nonzero section of a
multidegree-zero line bundle is nowhere zero on a component where it is
nonzero, and connectedness propagates this to all components, trivializing
the line bundle. Duality and Riemann–Roch give

\[
h^0(\omega_C\eta)=2,\qquad h^0(\omega_C^2)=6.
\]

In compact type the Jacobian is abelian of dimension three, so there are
63 nonzero roots and the source dimension is $63\cdot3=189$. The smooth
moduli stack has dimension six; its hyperelliptic divisor has dimension five.
A graph of a smooth genus-three curve alone does not distinguish that divisor.

`PacketImage.lean` proves the exact image of a supplied finite packet is the
supremum of its block images, and verifies invariance under label permutations,
invertible source frames, and compatible target frames. Its dimension theorem
uses actual card and block-finrank hypotheses. These statements verify
linear-algebraic parts of intrinsicness; they do not supply geometric descent.

## Every smooth curve

For a smooth nonhyperelliptic curve, the canonical model is a plane quartic.
Its 28 odd theta characteristics correspond to 28 distinct bitangents,
including hyperflex lines. At most six bitangents lie in a pencil: the dual
quartic has degree twelve, and each such dual point has multiplicity at least
two. The theta correspondence and dual-curve argument are recorded in
[Lehavi, Remark 1.13 and Lemma 6.5](https://arxiv.org/pdf/math/0111017v2).
For a hyperflex, the local dual branch has leading orders three and four, so
its multiplicity is at least two as well.

Choose three independent bitangent forms $x,y,z$. They exist because a
two-dimensional span would put all 28 in one pencil. The three coordinate
hyperplanes contain at most eighteen of the forms, so there is a fourth
$w=ax+by+cz$ with $abc\ne0$. Then

\[
xy,\ xz,\ yz,\ xw,\ yw,\ zw
\]

span all six quadrics: their coefficient determinant in order

\[
xy,xz,yz,x^2,y^2,z^2
\]

is $abc$. The finite counting/selection step is new in `FiniteQuadrics.lean`;
the determinant and abstract section adapter are in `PrymIndependent.Quadrics`.
An actual contained basis triple is an explicit Lean input, not a conclusion
of bounds on just three coordinate hyperplanes.

If $\theta_i=\mathcal O(D_i)$ and $\theta_j=\mathcal O(D_j)$ are distinct
odd theta characteristics, $\eta_{ij}=\theta_i\theta_j^{-1}$ is nonzero
two-torsion, and their section product belongs to $H^0(K_C\eta_{ij})$.
Its square maps to a nonzero scalar multiple of the product of their
bitangent forms. Thus all six quadrics above occur in the packet image.
Restriction of plane quadrics to the canonical quartic is an isomorphism
onto $H^0(2K_C)$. This proves surjectivity for **every** smooth plane quartic.

For a smooth hyperelliptic curve write

\[
C:y^2=\prod_{i=1}^8(x-a_i),\qquad \varphi=dx/y,
\]

with distinct $a_i$ and unbranched infinity. The target has basis

\[
(1,x,x^2,x^3,x^4,y)\varphi^2.
\]

The root for a branch pair $i,j$ gives products
$q_{ij}(1,x,x^2)\varphi^2$, where
$q_{ij}=(x-a_i)(x-a_j)$. Three pairs $12,13,23$ span all quadratics,
and therefore their blocks span the five polynomial target directions.
A four-plus-four branch partition gives two sections in the same root block
whose mixed product is a nonzero multiple of $y\varphi^2$. These sections
come from the actual factor double cover, described in
[Bruin, §2.2 and Theorem 5.1](https://arxiv.org/pdf/math/0408069).
Square-root notation denotes twisted sections or sections upstairs, rather
than rational functions on $C$. This supplies the sixth direction.

## Target matching on any stable graph

Write $g_v$ for the genus of a normalized component, $D_v$ for its incident
branches, $n_v=\deg D_v$, and $e$ for the number of nodes. A loop contributes
two incident branches. Stability says $2g_v-2+n_v>0$. The normalization
description of the target is

\[
0\longrightarrow H^0(C,\omega_C^2)\longrightarrow
 \bigoplus_v H^0(C_v,\omega_{C_v}^2(2D_v))
 \longrightarrow k^e\longrightarrow0.
\]

The last map subtracts the two double-pole coefficients at each node.
Local $H^1$-vanishing follows from negative degree of
$\omega_{C_v}^{-1}(-2D_v)$. **Independence of all node evaluations needs the
additional vanishing** for the evaluation kernel
$\omega_{C_v}^2(D_v)$, whose Serre dual has degree
$2-2g_v-n_v<0$, again by stability. This makes the matching conditions
independent and yields

\[
\sum_v(3g_v-3+2n_v)-e=6.
\]

`BoundaryLedger.lean` proves the handshake from actual endpoint data,
the integer ledger, both negative-degree criteria, and a split map on node
fibers. Applying Riemann–Roch, Serre duality and normalization to actual curves
remains external. Its Euler cycle rank requires a separate nonnegativity
input when used as a Betti number, since its graph structure does not assert
connectedness.

## All compact-type curves

A compact-type dual graph is a tree. The genera of its vertices sum to three;
rational vertices require valence at least three. There are exactly four
possibilities:

| Graph | Nodes | Stratum dimension | Spanning construction |
|---|---:|---:|---|
| Smooth genus three | 0 | 6 | Bitangents or branch-factor sections |
| Elliptic component joined to genus two | 1 | 5 | Four regular, one simple-pole, one double-pole direction |
| Chain of three elliptic components | 2 | 4 | Three regular, one middle simple-pole, two node directions |
| Rational trivalent center with three elliptic leaves | 3 | 3 | Three leaf regular directions and three residue products |

For completeness, a stable rational tree with one or two positive-genus
vertices is impossible, because a rational vertex would force at least three
positive-genus leaves. With three elliptic vertices, absence of rational
vertices gives the chain. Two stable rational vertices would force at least
four leaves, so the only other case is the trivalent star. Compact-type
roots are componentwise two-torsion line bundles with compatible node gluing;
no exceptional components are needed. The one-node version is described in
[Farkas–Ludwig, Example 1.3](https://arxiv.org/pdf/0804.4616).

### Elliptic plus genus two, at an arbitrary attaching point

Let $C=E\cup X$, with $p\in E$, $q\in X$. The normalized target has
dimensions two and five, with one matching condition. The filtration by
ordinary pole order has dimensions $4,5,6$: four component-supported
holomorphic quadratics; one new simple pole on $X$; one common double pole.

For roots $\eta=(\mathcal O_E,\eta_X\ne0)$, supported holomorphic source
sections glue because their values in the **dualizing node fibers** are zero.
Their squares give the elliptic regular line and three genus-two regular
directions. On genus two the roots corresponding to Weierstrass pairs $ij$
have unique twisted holomorphic sections $t_{ij}$ with divisor $W_i+W_j$.
The squares for $12,13,23$ are independent by branch-point evaluation.

At least one pair avoids the arbitrary point $q$, giving $t(q)\ne0$ in
the ordinary one-form fiber. Choose that $\eta_X$ and any nonzero
$\eta_E$. Evaluation from $H^0(K_E(p)\eta_E)$ is an isomorphism onto
its node fiber, while evaluation from $H^0(K_X(q)\eta_X)$ is onto.
Choose a global twisted section $s$ with matching node value one.
The product $s(0,t)$ has a nonzero simple-pole coefficient on $X$;

\[
 s^2
\]

has a nonzero common double-pole coefficient. This supplies the remaining
two filtration quotients. The attaching point need not be Weierstrass, so
this argument extends beyond the hyperelliptic boundary chart.

`CompactType.lean` constructs the seven-coordinate matching kernel and its
six-coordinate equivalence. Its actual product matrix has determinant $t$,
the simple-pole coefficient, with all lower filtration terms arbitrary.
`realized_compact_products_surjective` assumes six individual product
coordinate identities and a unit $t$, then proves surjectivity; the
multiplication map's rank is not an input.

### Chain of three elliptic curves

Let $C=E_1\cup E_2\cup E_3$, with distinct middle attaching points $p,q$.
The target has dimensions $2+4+2-2=6$. Supported holomorphic squares give
three regular lines: choose a root trivial on the desired component and
nontrivial on another.

Choose a root trivial on $E_2$ and nontrivial on both outer components.
A middle meromorphic differential with opposite nonzero residues at $p,q$
extends to the outer components, whose twisted pole evaluations are
isomorphisms. Multiplying it by the supported nonvanishing holomorphic
middle differential gives the one middle simple-pole direction.

Next choose a nontrivial middle root. Evaluation

\[
H^0(K_{E_2}(p+q)\eta_2)\longrightarrow
(K_{E_2}(p+q)\eta_2)_p\oplus(K_{E_2}(p+q)\eta_2)_q
\]

is an isomorphism because both $H^0(K_{E_2}\eta_2)$ and

\[
H^1(K_{E_2}\eta_2)
\]

vanish. Choose node values $(1,0)$, a nontrivial left root and trivial
right root; fill the left value and take zero on the right. Its square has
the first node double pole and zero second-node coefficient. Reverse left
and right for the other node. These six columns span without any special
condition on the attaching points. The Lean chain matrix has determinant

\[
t
\]

after normalizing the two nonzero node coefficients to one.

### Rational center and three elliptic leaves

Write $R=\mathbf P^1$, $D=p_1+p_2+p_3$. Supported holomorphic source
squares give the three regular leaf target lines. Choose a root nontrivial
on every elliptic leaf and trivial on $R$. The center source is

\[
H^0(K_R(D))\simeq\{(r_1,r_2,r_3):r_1+r_2+r_3=0\}.
\]

Every such residue vector extends to the leaves by their evaluation
isomorphisms. For $r=(1,-1,0)$, $s=(0,1,-1)$, the products

\[
r^2,\quad rs,\quad s^2
\]

give the node coefficient columns

\[
\begin{pmatrix}1&0&0\\1&-1&1\\0&0&1\end{pmatrix},
\qquad \det=-1.
\]

The central target $H^0(K_R^2(2D))=H^0(\mathcal O_R(2))$ evaluates
isomorphically at the three nodes: its evaluation kernel is

\[
H^0(K_R^2(D))=H^0(\mathcal O_R(-1))=0.
\]

Thus the three products span the quotient by the leaf regular lines.
Compatible root square trivializations can be fixed on this tree; their
gluing signs cancel in products. `CompactTrees.lean` constructs the residue
plane equivalence, verifies these componentwise product columns, and proves
the full six-column determinant is $-1$, regardless of the unspecified
regular terms. It also supplies the chain and star realization adapters.

These covers can have toric Prym directions even though the **base** curve
is compact type. In the star above the cover graph is $K_{2,3}$, of cycle
rank two. Omitting logarithmic/residue differentials would discard the
entire central spanning argument.

## Every irreducible curve with one node and smooth normalization

Let $C=X/(p\sim q)$, where $X$ is smooth of genus two and $p\ne q$.
The normalized target $H^0(K_X^2(2p+2q))$ has dimension seven. Matching
its double-pole coefficients leaves dimension six. The filtration by pole
order has dimensions

\[
3\quad\subset\quad5\quad\subset\quad6.
\]

Choose three Weierstrass points $W_1,W_2,W_3$ avoiding both $p,q$;
at least four of the six Weierstrass points remain available. The pair roots

\[
\eta_{12},\eta_{13},\eta_{23}
\]

have holomorphic twisted sections whose squares give three independent
regular quadrics. Holomorphic sections have zero dualizing node values,
so they descend for either gluing of their root.

Fix $\eta_X=\eta_{12}$, its root square trivialization, and its section

\[
t,\qquad t(p)t(q)\ne0.
\]

The two compatible node gluings differ by a sign. Choose normalized root
fiber frames at the two points with square trivialization one. The same
square trivialization descends for both signs. Evaluation

\[
H^0(K_X(p+q)\eta_X)\longrightarrow\text{two twisted residue fibers}
\]

is onto, since $H^1(K_X\eta_X)=H^0(\eta_X)=0$. Choose global sections

\[
s_+,s_-
\]

with allowed node values $(1,a)$ and $(1,-a)$, for $a\ne0$;
the dualizing sign has been absorbed into $a$. The mixed products

\[
s_+t,\ s_-t
\]

have simple-pole coefficient vectors $(u,v)$, $(u,-v)$, with $u,v\ne0$.
Their determinant is $-2uv\ne0$, so both simple-pole directions occur.
Finally $s_+^2$ supplies a nonzero matching double-pole direction.
The six products span the target. Hyperelliptic conjugacy of $p,q$ does
not affect this argument: neither $u$ nor $v$ vanishes.

Only four ordinary root blocks are needed for these six products: one
gluing for each pair $12,13,23$, and the opposite gluing for $12$.
`Nonseparating.lean` constructs the matching kernel, six coordinates, and
the product matrix with determinant $-2uv$. Its ring version explicitly
requires $2,u,v$ to be units; no characteristic-two conclusion is hidden.

The ordinary packet here has 31 nontrivial roots and source dimension 93.
The full compactified 63-sheet smooth-root data also contain ramified
types: at a generic one-node curve the counts are thirty ordinary roots
with nontrivial normalized restriction, one Wirtinger root, and sixteen
ramified types with multiplicity two. See
[Farkas–Ludwig, Example 1.4](https://arxiv.org/pdf/0804.4616).
The local spanning proof uses just the ordinary thirty, but it does not
identify this 93-dimensional fiber with a flat rank-189 source bundle.

## A finite boundary atlas, and its limits

`BoundaryLedger.lean` proves $\#V\le4$, $\#E\le6$ from the typed incidence,
genus-three Euler identity, and stability. Within these bounds,
`scripts/prym_m3_graph_atlas.py` exhaustively enumerates loops and multiple
edges, nonnegative component genera, and connectedness, then quotients by
every vertex permutation. It produces
`docs/Parshin/prym-m3-graph-atlas.json` and independently checks each record.
This is a **computational classification**, not a Lean proof of completeness.

An independent generator, `scripts/prym_m3_graph_contractions.py`, starts
from the five all-rational trivalent maximal graphs and contracts every edge
or loop. It produces exactly the same 42 isomorphism classes and checks the
saved arithmetic again. Its completeness interpretation uses the external
fact that stable weighted graphs refine to trivalent rational graphs; that
refinement theorem is not formalized here either.

| Number of nodes | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Weighted graph types | 1 | 2 | 5 | 9 | 12 | 8 | 5 |

There are 42 types in total. By cycle rank $b=0,1,2,3$ the counts are

\[
4,9,14,15.
\]

For a geometric stable curve, the ordinary generalized Jacobian has torus
rank $b$ and abelian dimension $\sum g_v=3-b$. In characteristic zero its
locally free two-torsion therefore has size

\[
2^{2\sum g_v+b}=2^{6-b}.
\]

The corresponding numbers of nonzero ordinary roots are $63,31,15,7$.
Lean proves the exponent ledger, not the Jacobian or torsion count. The
atlas explicitly distinguishes these ordinary roots from compactified
smooth-root labels and their multiplicities.

The new geometric proofs cover five graph types: the four compact-type
types and the irreducible one-node type. **Thirty-seven graph types remain**
outside the spanning proofs in this iteration; they all have a
nonseparating node and at least two nodes. A graph does not encode marked
point positions, special linear series, admissible-cover choices, or
smoothing-dependent integral frames. Therefore 42 graph types do not turn
the remaining problem automatically into 42 fixed matrix calculations.

## What to establish next

The next geometric test is a two-node noncompact-type chart: build its
twisted normalization evaluation spaces, retain both component forms and
graph residue directions, and determine the genuine product image for all
attaching points. The atlas orders these tests by node count and cycle rank.
An image defect, if one occurs, should be recorded with its precise root
packet and geometric locus rather than inferred from one raw presentation.

Separately, specify the family moduli problem. Over compact type, the
relative Jacobian is an abelian scheme and its nonzero two-torsion cover
remains finite étale of degree 63. Anti-Hodge bundles and multiplication
provide a rank-189 source and rank-six target after the usual root-gerbe
descent; the fiberwise argument yields a rank-183 kernel. This uses standard
family geometry not built in Lean. Across nonseparating strata a chosen
admissible-cover/twisted-root compactification must account for ramification,
ghost inertia, and label descent. Source Hodge rank two for a specified
connected cover can remain constant while its component and toric parts
change. A jump in ordinary root count is a different issue.

Finally, field-level surjectivity and a regular geometric map do not by
themselves certify a polynomial presentation as the correct integral Hodge
frame. The existing `PrymIndependent` frame and metric laws apply once
those actual objects are identified. This iteration does not claim a
uniform integral stable-boundary frame theorem.

## Verification

The fresh validation record is `docs/Parshin/prym-m3-validation.json`;
declaration receipts are `docs/Parshin/prym-m3-axioms.log`.
They distinguish the targeted Lean build, permitted-axiom audit, static
source gate, and computational atlas. Reproduce the scoped verification:

```sh
lake build RequestProject.Parshin.PrymM3
lake env lean RequestProject/Parshin/PrymM3/Audit.lean > docs/Parshin/prym-m3-axioms.log
python3 scripts/check_axioms.py RequestProject/Parshin/PrymM3/Audit.lean docs/Parshin/prym-m3-axioms.log
python3 scripts/prym_m3_graph_atlas.py --check
python3 scripts/prym_m3_graph_contractions.py --check
```

The package contains 69 theorems, 33 definitions and one authored structure.
The fresh audit requests 107 receipts, including the structure's constructor
and three projections. Each uses only `propext`, `Classical.choice` and
`Quot.sound`; no added axiom or admitted proof occurs. The validation recorder
`scripts/verify_prym_m3.py` records these gates, source hashes and both atlas
computations from the supplied fresh compiler logs.

The public entry does not import the concurrent unfinished `PrymTriple`
umbrella. No general repository build is claimed by this scoped validation.
