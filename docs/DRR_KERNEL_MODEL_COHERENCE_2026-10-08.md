# DRR: actual finite-kernel-model coherence — 2026-10-08

This iteration extends the auxiliary-lift result at `ad0e4e4` to independently chosen finite kernel models. The actual ambient geometric sequence and projective embedding remain fixed. The statements compare integral maps on the original determinant lines; no equality of maps is installed as an input.

## Constructed comparison

Let `E : A → B → C` be the original degreewise exact two-term sequence, `Q = ker(d_C)`, and `M → A`, `P → A` actual finite projective models. Let `L`, `T` be raw compatible quotient lifts over these models. An actual kernel comparison `f : M → P` comes with an original augmentation homotopy `H : a_P f ≃ a_M`. The S4 comparison producer supplies both for independently chosen models.

Projectivity, original exactness and the full integral H⁰/H¹ equivalences construct `u : Q → P⁰` with

\[
d_Pu=f^1\ell_L-\ell_T,\qquad
i_0a_P^0u=r_L-r_T+i_0H\ell_L.
\]

The actual middle comparison is

\[
g^0(a,q)=(f^0(a)+u(q),q),\qquad g^1=f^1.
\]

The kernel injection commutes with `f` strictly; the quotient projection is literally preserved. Its ambient augmentation homotopy is the original `i₀H`. The two already proved middle quasi-isomorphisms then prove `g` is a quasi-isomorphism on the entire integral cohomology, including torsion.

Only quotient H¹ vanishes. No kernel or middle H¹ vanishing, splitting or torsion-freeness is imposed. The correction construction itself does not use quotient H¹ vanishing; that condition enters the genuine augmented middle-model comparison.

## Actual determinant calculation

An integral section of the kernel cone produces an integral section of the middle cone with zero quotient coordinate. The actual ordered middle-cone splitting factors into:

1. the exchange of the quotient cycles with the target degree-one term;
2. the kernel cone splitting, with the quotient cycles preserved;
3. an integral upper shear with block `(u,-ℓ_L)`;
4. the exchange of the quotient cycles with the source degree-one term.

The shear determinant is one. Both exchange signs are computed. In mixed product coordinates the determinant is

\[
(-1)^{\operatorname{rk}M^1\operatorname{rk}Q}
\,\det(\operatorname{Cone}f)\,
(-1)^{\operatorname{rk}Q\operatorname{rk}P^1}.
\]

The actual row splittings translate this calculation to arbitrary supplied generic determinant frames on both middle modules. The resulting multiplicative identity retains the two row scalars and does not assume a special product basis or a free integral generator.

The insertion's quotient crossing sign cancels the corresponding source sign in this identity. The original normalized cone correction remains the same, since the degree-one terms are exactly those of `M` and `P`. This proves the integral determinant square

\[
\det(g)\circ I_L
=I_T\circ\bigl(\det(f)\otimes\mathrm{id}_Q\bigr)
\]

In Lean the same square is written using `LinearEquiv.trans`. S6 uniqueness identifies the constructed transports with the independently normalized model comparisons using the proved ambient homotopy, rather than assuming determinant naturality.

## Genuine geometric consumer

`CurveInsertionKernelCoherence` specializes the result to the original divisor sheaf sequence on a projective flat arithmetic curve with finite-flat horizontal Cartier support. The quotient finiteness, projectivity and full H¹ vanishing are the existing geometric outputs.

The new theorems prove source-model change, simultaneous source/target model change, and simultaneous changes of both models and raw auxiliary lifts, for the already published `curveInsertionToModel` and `curveInsertionFromLift`. Their original integral quotient lattice, S6 normalization, degree-one dual and torsion are retained.

Public entrypoints:

- `ExtensionModel.KernelComparison.correction_exists`
- `ExtensionModel.KernelComparison.augmentationHomotopy`
- `ExtensionModel.KernelComparison.comparison_isQuasiIso`
- `ExtensionModel.KernelComparison.cone_factor`
- `ExtensionModel.KernelComparison.cone_scalar_rows`
- `ExtensionModel.KernelComparison.insertion_transport_square`
- `ExtensionModel.KernelComparison.insertionToModel_sourceChange`
- `ExtensionModel.KernelComparison.publishedInsertion_sourceChange`
- `Divisor.curveInsertionToModel_sourceChange`
- `Divisor.curveInsertionToModel_modelsChange`
- `Divisor.curveInsertionFromLift_modelsChange`

All names above are under `ArithCoh.DRR`.

## Verification scope

The adjacent focused build log and JSON receipt audit every public/private/generated declaration in the five new implementation modules. The gate checks kernel status, permits only `propext`, `Classical.choice`, `Quot.sound`, scans the local import closure for placeholders or new axiom commands, and hashes the sources, configuration and unchanged compiler execution chain. This is a focused checkpoint, not a new full repository build.

The successful gate compiled 8,492 focused jobs and exhaustively checked 56 declarations across the five implementation modules. The 467-file local import closure had no forbidden placeholders or new axiom commands. Source, configuration and compiler-chain hashes were unchanged; the only collected axioms were the three standard Lean axioms listed above.

Only optional theorem-search premise metadata is excluded for the three large geometric signatures, using Lean's documented library-suggestion deny-list. Their proof terms and all kernel/axiom checks remain included in the exhaustive audit.

## Remaining work

Finite source/target model changes and compatible auxiliary lifts are now addressed for the original fixed ambient sequence. Changes of embedding, agreement with the separately normalized H¹-acyclic frontend, iterated geometric divisor coherence, the ambient snake/derived Ext connecting comparison, supported quotient/norm/Deligne-pairing realization and vertical insertion still require proofs.

Absolute global Mumford integrality and normalization, node gluing, GAGA bijectivity and Hodge/Quillen isometry are separate obligations. This iteration does not assert full arithmetic DRR or a genus-three BMY inequality.
