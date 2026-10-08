# Successive insertion coherence and actual integral comparison units — 2026-10-08

Branch: `codex/parshin-ramification`. This extends the complete cross-effect base-change checkpoint `dff4183ba2cc6fcc7de67398b3bef9a700131645`. All declaration names below are under `ArithCoh.DRR.PairingMaps`.

## Actual successive insertion maps

For actual integral linear equivalences

\[
i:A\otimes_R C\xrightarrow{\sim}B,
\qquad j:B\otimes_R D\xrightarrow{\sim}E,
\]

`composeInsertion` constructs

\[
I=j\circ(i\otimes\mathrm{id}_D)\circ\mathrm{assoc}^{-1}:
A\otimes_R(C\otimes_R D)\xrightarrow{\sim}E.
\]

It evaluates on a pure tensor as `j(i(a ⊗ c) ⊗ d)`. For a third supplied insertion, `composeInsertion_assoc` proves equality of the two actual composite maps after the displayed canonical tensor reassociation. No associativity conclusion is supplied as a hypothesis.

The positive cancellation comparison is

\[
\boxed{
\operatorname{quotient}(I)=
(\operatorname{quotient}(i)\otimes\mathrm{id}_D)
\circ\mathrm{assoc}^{-1}\circ(\mathrm{id}_{A^\vee}\otimes j^{-1}).
}
\]

`quotient_compose` proves this equality of integral linear equivalences on every vector, using actual insertion surjectivity and tensor induction. It requires invertibility of `A`; no invertibility of the other factors is assumed.

For inverse cancellation, `successiveDualCancellation` first applies `i`, then the actual `quotientDual j`. `iteratedDualEvaluation` retains the final evaluation of `Dᵛ ⊗ D`, and `iteratedQuotientDual` curries this actual evaluation equivalence. `quotientDual_compose` proves

\[
\boxed{\operatorname{quotientDual}(I)=\operatorname{iteratedQuotientDual}(i,j).}
\]

On pure tensors, evaluation is exactly

\[
(a\otimes\phi,c\otimes d)\longmapsto
\phi\bigl(j(i(a\otimes c)\otimes d)\bigr).
\]

This successive construction assumes invertibility of `E` and `D`. It does not choose integral generators, discard the intermediate module, or replace evaluation by a Picard-class equality. `crossEffect_compose` joins the inverse cancellation square with the positive one for a second pair of successive insertions.

These are identities for the supplied ordinary tensor/dual line maps. They preserve the signs already present in the insertions. They do **not** assert that independently constructed geometric filtration maps have been identified with these composites; graded determinant-functor permutation/filtration coherence and geometric model comparison remain obligations.

## Integral units are outputs of actual maps

For an invertible integral module `M`, Mathlib's proved `Module.Invertible.toModuleEnd_bijective` identifies scalar multiplication `R → End_R(M)` with every actual endomorphism. `endScalar` obtains the scalar of the actual map. For an automorphism `e`, `automorphismUnit` obtains its scalar and the inverse scalar from `e` and `e⁻¹`, and proves both unit equations. `automorphismUnit_spec` identifies the constructed unit action with the actual automorphism.

For two actual maps `f,g:P ≃ₗ[R] Q` with invertible target `Q`, `comparisonUnit` applies this construction to `f⁻¹.trans g` on `Q`. It proves

\[
\boxed{g=f\,;\,\mathrm{smul}(u(f,g)),\qquad
u(f,g)\in R^\times\text{ uniquely}.}
\]

`existsUnique_comparisonUnit` proves the full uniqueness statement. The source may be any module with the displayed equivalences. The unit interface uses additive commutative monoids, so it applies directly to Mathlib's tensor modules as well as to modules with an explicit additive group.

The actual units satisfy

\[
u(f,f)=1,\qquad
u(f,h)=u(f,g)u(g,h),\qquad
u(f,g)=u(g,f)^{-1}.
\]

For every commutative `R`-algebra `S`, `comparisonUnit_baseChange` proves that the comparison unit of the extended maps is the image of the integral unit under `Rˣ → Sˣ`. No flatness or integral free generator is required.

## Exact normalization obstruction for the cross-effect

Given two actual insertions `i,i'` with the same source and target, and similarly `j,j'`, let `u=u(i,i')` and `v=u(j,j')`. `crossEffect_comparisonUnit` derives

\[
\boxed{X(i',j')=X(i,j)\,;\,\mathrm{smul}(uv^{-1}).}
\]

The units are constructed outputs, rather than assumed normalizing scalars. This theorem assumes invertibility of the two insertion targets `B,E`, and of `D` for the positive cancellation.

If additionally `C,F` are invertible, the cross-effect target `Cᵛ ⊗ F` is invertible. `comparisonUnit_crossEffect` identifies its actual comparison unit with `uv⁻¹`, and `crossEffect_eq_iff_comparisonUnit_eq` proves

\[
\boxed{X(i,j)=X(i',j')\quad\Longleftrightarrow\quad u(i,i')=u(j,j').}
\]

Thus a residual relative unit cannot disappear merely because the determinant classes agree. The one-way common-unit cancellation theorem needs no extra invertibility of `C,F`.

## Exact Lean declarations and paths

| Implementation file | Main declarations |
|---|---|
| `RequestProject/DRR/PairingMaps/InsertionCoherence.lean` | `composeInsertion`, `composeInsertion_assoc`, `iteratedQuotient`, `quotient_compose`, `successiveDualCancellation`, `iteratedDualEvaluation`, `iteratedQuotientDual`, `quotientDual_compose`, `crossEffect_compose` |
| `RequestProject/DRR/PairingMaps/UnitComparison.lean` | `endScalar`, `automorphismUnit`, `automorphismUnit_spec`, `comparisonUnit`, `existsUnique_comparisonUnit`, `comparisonUnit_cocycle`, `comparisonUnit_inverse`, `comparisonUnit_baseChange`, `crossEffect_comparisonUnit`, `comparisonUnit_crossEffect`, `crossEffect_eq_iff_comparisonUnit_eq` |

The existing `IntegralModel.lineInvertible` instances allow specialization to the already constructed two-term integral insertions. The umbrella and exhaustive kernel audit include both new implementation modules and consumer checks of their principal results.

## Why this does not prove global Mumford normalization

The unit theorem compares **two maps already constructed over `R`**. It does not apply to a map supplied only over the generic field. Applying it to the generic Mumford map before proving that map integral would be circular.

In particular, the earlier `ArithCoh.Mumford.integral_iff_spanSingleton_eq_one` and `mumford_generic_section_descent` retain their universal scalar input. An integral map on tensor powers and a merely generic Mumford map do not constitute the two integral maps required here. Nor does existence of a unit determine its value, its geometric normalization, or its global compatibility over the moduli stack.

Still required are the actual geometric finite perfect models and their resolution/filtration comparisons, the supported determinant-to-norm/Deligne-pairing identification, construction of the generic normalized Mumford section and its integral comparison, global-to-local node gluing, and Sparkie's Hodge/spectral/Quillen realization. No full geometric DRR or metric isometry is asserted.

## Verification

The final focused frozen-source gate passed **8,054 Lake jobs**. It kernel checked **138 declarations in 7 implementation modules**, including private and generated declarations. The exact transitive axiom set is `propext`, `Classical.choice`, `Quot.sound`. The source guard passed over 29 local Lean files. All frozen source/configuration and compiler-chain hashes remained unchanged. Publication parent: `2bc70a49911df16f7f95e76692a264a4624ca56f`.

The adjacent `.verification.json` and `.focused-check.txt` record the exact target, source/import-closure hashes, compiler execution chain and exhaustive audit counts. This receipt certifies the focused package and import closure. It does not claim a full shared-tree build.
