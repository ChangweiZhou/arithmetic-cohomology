# Multiple-node Prym lattices and detector selection

Research and Lean checkpoint, 2026-10-07. This continues the iteration in `g3_parshin_iteration_2026-10-07.md` alongside the other chat's [genus-three determinant package](PRYM_G3_ITERATION.md). The new package is `RequestProject.Parshin.PrymMultiNode`. Its purpose is to establish concrete multiple-node and analytic calculations, identify unjustified geometric inferences, and make the remaining upper-bound problem more precise.

The calculations below do not prove an arithmetic BMY inequality. The actual geometric Prym source and its global metric-compatible determinant comparison still have to be constructed. The independent lower bound for the kernel degree remains open.

## What is now proved in Lean

### Commuting root-label actions and dependent cycles

`Transvections.lean` defines the actual action on pairs `(p,q)` of vectors over `ZMod 2`:

\[
T_v(p,q)=(p+\langle q,v\rangle v,q).
\]
It proves that these isotropic transvections are commuting involutions, gives the additive ghost action for arbitrary genus and any finite list of cycles, and preserves the nonzero labels. Vector dependencies are permitted; they are not replaced by an independent-cycle hypothesis.

`Census.lean` computes the finite genus-three orbit partitions using kernel-checked `decide`, not native execution:

| Cycles | Orbit sizes and counts | Total orbits |
|---|---|---:|
| Two independent | 15 singleton, 16 size-two, 4 size-four | 35 |
| Three independent | 7 singleton, 12 size-two, 6 size-four, 1 size-eight | 26 |
| Theta: `e1,e2,e1+e2` | 15 singleton, 12 size-four | 27 |
| K4: six coedges | 7 singleton, 7 size-eight | 14 |

Every nonzero individual cycle fixes 31 of the 63 labels and exchanges 16 pairs. The code also computes finite Fourier character traces for the representation with three literal permutation coordinates at each label. These traces are not an identification of the geometric Hodge representation.

### A root stabilizer can act on the Hodge coordinates

`GeometricK4Model.lean` supplies an explicit normalization matching model. Its section module is the actual kernel of

\[
(s_0,s_1,s_2,s_3)\longmapsto(s_0-s_1,s_2-s_3),
\]
with coordinates `(x,x,y,y)` and dimension two. The four-cut ghost fixes the corresponding root label in the finite K4 action but its component gauge sends `(x,y)` to `(x,-y)`.

On the three symmetric product coordinates it acts by `diag(1,-1,1)`, with trace 1 and determinant -1. The actual component multiplication kills the mixed `xy` coordinate: sections supported on the two disjoint component groups have zero componentwise product. The source symmetric coordinate and its multiplication image are therefore explicitly distinguished.

This is a proved representation and section-matching model, with a candidate geometric interpretation. Lean does not construct a stable curve, a twisted root, or its Hodge bundle. It establishes the concrete obstruction to inferring the entire source action from root-label permutations alone. In particular, the K4 literal permutation trace of 42 for the trivial character cannot be promoted to a Hodge multiplicity without checking the stabilizer action.

### Actual two-node invariant algebra

`MultiQuadratic.lean` constructs the iterated quadratic algebra

\[
B=A[z_1,z_2]/(z_1^2-t_1,z_2^2-t_2)
\]
using actual quadratic algebras, and two commuting algebra ghosts. When 2 is invertible and the source character frame is specified, it classifies the complete simultaneous invariant module. A coordinate with character `(a,b)` has invariant generator `z1^a z2^b`.

`Lattice.lean` proves that scalar extension of this classified invariant inclusion has determinant

\[
z_1^{m_1}z_2^{m_2},
\]
where `mi` counts the coordinates odd under the individual ghost. Correlated or nonfaithful source characters are allowed. The base algebra still carries the full two-generator action; restricting it to the diagonal subgroup changes its invariant module.

`Results.lean` constructs the explicit two-independent-cycle character frame with multiplicities 105,36,36,12. Its rank is proved to be 189, both odd margins are proved to be 48, and its actual invariant adjunction determinant is

\[
\boxed{t_1^{24}t_2^{24}}.
\]
This proves the algebra calculation without a supplied determinant order. Producing that character frame from the geometric Prym packet remains a separate task. Interpreting the ring identity as exact boundary orders also requires the geometric adjunction identification and regular node parameters. The actual algebra proof treats two nodes, not every possible number of nodes.

### Integral frames retain factors at 2

`ExchangeLattice.lean` classifies the invariants of the semilinear exchange `(u,v)↦(star(v),star(u))` over `B=A[z]/(z²-t)` without inverting 2. They have the actual A-basis `(1,1),(z,-z)`. The scalar extension of the invariant inclusion has matrix and determinant

\[
\begin{pmatrix}1&z\\1&-z\end{pmatrix},\qquad -2z.
\]
The block matrix for 48 scalar exchanged pairs has determinant `2^48 t^24`. Walsh frame changes of sizes 2,4,8 have determinants `-2,2^4,2^12` respectively. These are actual matrix computations, not prescribed orders.

Away from 2 the exchange and character frames differ by a unit, so their boundary order agrees. An integral or metrized calculation must account for the frame factors. In characteristic 2 this semilinear exchange matrix has determinant zero. This is a statement about the involution model; it does not construct or analyze a characteristic-two μ2 root stack.

### Uniform analytic selection in every rank

`DetectorSelection.lean` starts with a surjective complex `r×m` matrix. Cauchy–Binet proves that a maximal minor is nonzero; a finite maximum then selects an invertible detector and proves

\[
0\le\gamma\le\tfrac12\log\binom mr.
\]
The theorem includes positive diagonal cometric weights, supplied invertible analytic normalizing frames, and separate choices at finitely many embeddings. Equal columns attain the bound in rank one.

For `r=6,m=189`, the constant is

\[
\tfrac12\log(58\,429\,377\,468)\simeq12.39554232.
\]
This settles the pointwise gain estimate for all mixed columns in normalized analytic coordinates. The chosen columns need not form whole Prym blocks, an integral detector, or one global algebraic subbundle. Different embeddings may select different minors.

The arithmetic limitation is also proved with the actual packet `[a,1]`. For positive integers `a`, the projection cokernel has cardinality `a`, while

\[
\gamma_{\rm sel}=\tfrac12\log\frac{1+a^2}{a^2}\le\tfrac12\log2,
\qquad
\log a+\gamma_{\rm sel}=\tfrac12\log(1+a^2).
\]
Thus uniform analytic selection does not bound the integral projection cost. In this scalar example the full comparison contribution cancels that cost exactly. It is not a counterexample to the combined normalized height budget or arithmetic BMY.

### Anti-invariant cycles beyond the base graph

`BoundaryCoverGraph.lean` treats any linear incidence map β, doubles its edge coordinates, and makes the deck action exchange each lifted pair while fixing vertices. The lifted boundary uses the sum of each pair. The full anti-invariant cycle module is explicitly isomorphic to the original edge-coordinate module via `a↦(a,-a)`; its boundary vanishes identically. This works without inverting 2 as a module calculation, with the usual distinct plus/minus interpretation away from characteristic 2.

Over a field with finite edge set and finite-dimensional coefficients its dimension is `#E·dim W`. With rational scalar coefficients, a separating base edge gives one anti cycle; a two-edge banana gives two. Geometric realization requires that the component covers be connected, so the deck action fixes the lifted vertices.

This provides a precise graph calculation behind the other chat's correction: trivial separating root-label monodromy does not imply a toric-free Prym source. The Prym monodromy and Friedman–Smith rank-two interpretation are external geometric inputs; [Casalaina-Martin–Grushevsky–Hulek–Laza, Proposition 4.3 and §9.2.1](https://arxiv.org/pdf/1403.1938) describe those geometric structures. They are not asserted as new Lean theorems.

## A conditional reduction for determinant gluing

There is a useful paper-level route that needs less information than a full simultaneous Hodge decomposition. Assume the actual compactified source and its invariant pushforward are locally free on suitable normal charts over `Z[1/2]`. Assume also that each individual boundary ghost has the geometric negative rank 48 along its boundary divisor. Then the determinant ghost character is trivial for every generator and the adjunction determinant has order 24 along every nonseparating divisor.

If such determinant lines and adjunction sections have been constructed, their comparison is determined by those height-one orders: on a normal integral locally Noetherian scheme, Cartier divisor classes inject into Weil divisor classes. [Stacks Project, Lemma 31.28.6](https://stacks.math.columbia.edu/tag/0BE8) supplies this normality fact. Under these conditions the divisor correction is `24ΣDi`, with no additional divisor supported only in codimension at least two.

This does not establish the hypotheses. It does not identify the packet or its multiplication map at intersections, control metric asymptotics, or remove separating-source Prym degeneration. In particular, trivial determinant character is weaker than trivial action on every root block.

## Remaining acceptance gates

1. **Geometric producer.** Construct the actual root-cover source, invariant lattices and multiplication map; prove their base change and gluing; account for the K4 stabilizer action and the separating/FS2 graph cases. The characteristic-two case requires a separate construction.
2. **Global metric bridge.** Construct the canonical determinant identification for the actual projective kernel/image sequence with its sub/quotient metrics and finite torsion term. The other chat has proved projectivity, explicit ideal-degree operations, and a concrete symmetric quotient metric; these do not yet supply the complete geometric bridge. Retain every RR, vertical, torsion and number-field term. Reuse the established Sparkie integral Serre determinant map rather than reverting it to a conditional Picard identity.
3. **Independent kernel degree bound.** Prove a lower bound for the actual kernel arithmetic degree that controls the corrected normalized height. The analytic selection result and determinant correction do not give this bound. Neither an algebraic class identity nor surjectivity nor a unit minor supplies the missing metric estimate.

## Validation and collaboration

The package contains nine proof modules, 120 theorems, 73 definitions and 10 abbreviations. The machine-readable receipts and exact source hashes are in `PRYM_MULTINODE.validation.json`; the build and fresh axiom logs accompany them. The audit explicitly lists all 203 authored declarations in this package, including its model definitions. It checks only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`; there are no admitted proofs or new axioms.

The other chat's package is at commit `a4ed1ab4e15785bc77d00c5e6a1f9bdcb26e7322`. Its source hashes are checked against its recorded validation. This package imports its actual quadratic chart and is built alongside its umbrella and audit. Research corrections and the precise scope of the new proofs are handed back to that chat. The new work is local to the shared `codex/parshin-ramification` checkout pending a subsequent push request.
