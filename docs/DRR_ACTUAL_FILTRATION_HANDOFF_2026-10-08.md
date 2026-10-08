# DRR determinant coherence from actual integral filtrations — 2026-10-08

This extends the insertion and comparison-unit checkpoints through `a12f0df60743d2ab54a568dac230078f665aebc1`. The implementation is under `ArithCoh.DRR.InsertionMaps`. It supplies actual short-filtration coherence, rather than assuming equality of the independently constructed determinant maps.

## Input and resulting maps

Let `d:M₀ → M₁` be an actual differential over a commutative ring `R`. In both degrees choose nested submodules

\[
A_i\subseteq B_i\subseteq M_i,
\qquad d(A_0)\subseteq A_1,\qquad d(B_0)\subseteq B_1.
\]

Set `C=B/A`, `E=M/B`, and `F=M/A`, taking the actual submodule and quotient modules in both degrees. `SubcomplexFiltration` constructs the restricted and quotient differentials and the four sequences

\[
0\to A\to B\to C\to0,\quad
0\to B\to M\to E\to0,\quad
0\to C\to F\to E\to0,\quad
0\to A\to M\to F\to0.
\]

All degreewise injection, surjection and exactness claims, all differential squares, and all filtration squares are proved from inclusions and quotient maps. None is supplied as a cohomology or determinant conclusion.

Supply `IntegralDeterminantData R K` for the twelve actual terms, over a field `K` with an `R`-algebra structure and `FaithfulSMul R K`. These frames retain equality with the actual generic image lattice. They are not free integral generators. Assume projectivity over `R` of the six quotient terms `C₀,C₁,E₀,E₁,F₀,F₁`, exactly as needed for the existing canonical integral sections. The producer does not assume these projectivity hypotheses to establish the four exact rows.

The main theorem `SubcomplexFiltration.canonicalInsertion_coherent` proves

\[
\boxed{
(\iota_{A,B}\otimes\mathrm{id}_E);\iota_{B,M}
=\mathrm{assoc};(\mathrm{id}_A\otimes\iota_{C,F});\iota_{A,M}
}
\]

as actual integral linear equivalences

\[
(\lambda(A)\otimes_R\lambda(C))\otimes_R\lambda(E)
\xrightarrow{\sim}\lambda(M).
\]

Here every `ι` is the existing independently constructed `canonicalInsertionMap` for its actual exact two-term sequence. The conclusion is not merely an equality of determinant classes or values at selected generators.

## Proof mechanism

`FiltrationSquare` takes four actual exact rows and their three module-map squares, without any splitting or determinant identity. Given integral sections of the first two rows, `quotientSection` and `totalSection` construct compatible sections of the two other rows. `split_square` then proves equality of the two actual product splittings after the canonical reassociation.

`genericRowSplit_square` proves the corresponding scalar-extension square through the explicit tensor/product identifications. The previously checked ordered-basis composition, direct-sum and associator determinant lemmas yield `rowScalar_filtration`:

\[
\det(Q)\det(P)=\det(V)\det(U).
\]

It holds in arbitrary supplied generic bases and for every integral section of all four rows, since section independence is already proved. `rowDeterminantMap_filtration` upgrades this to equality of the full integral tensor determinant-module maps.

`insertionScalar_filtration` applies the row identity in both degrees, retaining the inverse degree-one determinant. `filtrationSign` derives the graded sign equality from the actual row ranks:

\[
\begin{aligned}
b_1&=a_1+c_1,& f_0&=c_0+e_0,\\
b_1e_0+a_1c_0&=a_1f_0+c_1e_0.
\end{aligned}
\]

`twoTermInsertionMap_filtration` and `canonicalInsertionMap_filtration` prove the resulting actual map identities. The differentials and their extension blocks remain present throughout; no splitting of cohomology or replacement of the full degree-one cokernel is used.

Finally, `SubmoduleFiltration` constructs all four exact rows from `A ≤ B ≤ M`, and `SubcomplexFiltration` constructs their actual differential squares. This removes the exact-row and compatibility assumptions from the final producer-consumer theorem; the nested submodules, differential stability, determinant frames and quotient projectivity are its remaining inputs.

## Exact declarations

| File | Main declarations (under `ArithCoh.DRR.InsertionMaps`) |
|---|---|
| `RequestProject/DRR/InsertionMaps/Filtration.lean` | `FiltrationSquare`, `FiltrationSquare.quotientSection`, `FiltrationSquare.totalSection`, `FiltrationSquare.split_square`, `genericRowSplit_square`, `rowScalar_filtration` |
| `RequestProject/DRR/InsertionMaps/FiltrationTwoTerm.lean` | `rowDeterminantMap_filtration`, `insertionScalar_filtration`, `filtrationSign`, `twoTermInsertionMap_filtration`, `canonicalInsertionMap_filtration` |
| `RequestProject/DRR/InsertionMaps/SubmoduleFiltration.lean` | `submoduleExactRow`, `SubmoduleFiltration.smallRow`, `SubmoduleFiltration.quotientRow`, `SubmoduleFiltration.square` |
| `RequestProject/DRR/InsertionMaps/SubcomplexFiltration.lean` | `SubcomplexFiltration.restrictedDifferential`, `SubcomplexFiltration.innerSequence`, `SubcomplexFiltration.middleSequence`, `SubcomplexFiltration.totalSequence`, `SubcomplexFiltration.quotientSequence`, `SubcomplexFiltration.square0`, `SubcomplexFiltration.square1`, `SubcomplexFiltration.canonicalInsertion_coherent` |

The umbrella `RequestProject.DRR.InsertionMaps` imports the four new implementation modules. Its exhaustive kernel audit now selects ten implementation modules, including public, private and generated declarations.

## Scope and next geometric obligations

This proves one load-bearing part of determinant-functor coherence: the two paths through a supplied compatible short filtration, and a concrete producer of that filtration from nested integral subcomplexes. It does not construct compatible finite models of geometric divisor-insertion sheaves, prove independence for every resolution or roof, or identify the supported quotient determinant with a geometrically normalized Deligne pairing.

In particular, global Mumford integrality and normalization are still separate. A relative insertion identity does not fix the absolute Mumford section: the constant determinant-line twist obstruction recorded in `DRR_MUMFORD_ROUTE_AUDIT.md` remains. The previous comparison-unit theorem requires two already-integral maps; the present filtration theorem does not change that requirement. Global-to-local node gluing and the actual Hodge/spectral/Quillen realization also remain open.

The next algebraic realization target is to construct a compatible finite geometric insertion model carrying these actual filtration maps, then compare its normalization with the chosen S6 determinant transport. The new theorem should be reused at that interface instead of asking for a determinant-filtration equality as input.

## Verification

Individual focused compilation passed for all four implementation modules, culminating in the full concrete subcomplex theorem. The final exhaustive audit passed **235 public/private/generated declarations across ten implementation modules**, including 80 declarations in the four new modules. Its exact transitive axiom set is `propext`, `Classical.choice`, `Quot.sound`. The focused Lake build passed 8,056 jobs; the source guard passed over 31 local Lean files, and all frozen source/configuration/compiler-chain hashes stayed unchanged.

The adjacent `.verification.json` and `.focused-check.txt` retain the exact target, per-module counts, frozen local import/configuration hashes, compiler execution-chain hashes and compiler output. The receipt states its precise focused scope; it does not claim a full shared-tree build or full geometric DRR.
