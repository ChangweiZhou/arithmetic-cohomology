# Actual integral cross-effect maps — 2026-10-08

Branch: `codex/parshin-ramification`. This extends the integral insertion checkpoint `8f48700bdf039ff2e40b884617f2549516cf6c15`. The adjacent verification receipt records the frozen sources and exact publication parent.

## What is constructed

For actual integral linear equivalences

\[
i:A\otimes_R C\xrightarrow{\sim}B,
\qquad j:D\otimes_R F\xrightarrow{\sim}E,
\]

with `B` and `D` invertible, dual evaluation constructs the actual equivalences

\[
A\otimes_R B^\vee\xrightarrow{\sim}C^\vee,
\qquad D^\vee\otimes_R E\xrightarrow{\sim}F.
\]

The first map is characterized on pure tensors by

\[
(a\otimes\phi)\longmapsto
\bigl(c\longmapsto\phi(i(a\otimes c))\bigr).
\]

The second sends `ψ ⊗ j(d ⊗ f)` to `ψ(d) f`. Both are built from actual tensor associators, symmetries and the canonical evaluation equivalence. Their bijectivity follows from the actual insertion equivalences and invertibility, not from a Picard-class identity.

Their tensor product is the negative horizontal cross-effect comparison

\[
\boxed{
(A\otimes B^\vee)\otimes(D^\vee\otimes E)
\xrightarrow{\sim}C^\vee\otimes F.
}
\]

For divisor insertions of a coefficient bundle and the structure bundle, `C` and `F` are intended to be their quotient determinant lines. The target is the **inverse** normalized quotient line. The theorem does not yet identify these finite models with the geometric sheaf insertions or with the Deligne pairing.

## Naturality and normalization

`crossEffect_naturality` is equality of actual integral linear equivalences. Under six line isomorphisms, the source transforms by

\[
(\alpha\otimes(\beta^{-1})^\vee)
\otimes((\delta^{-1})^\vee\otimes\varepsilon),
\]

and the target transforms by `(γ⁻¹)ᵛ ⊗ ζ`. The insertions are conjugated by these same isomorphisms. No comparison scalar is assumed.

If the insertions are rescaled by **integral units** `u` and `v`, the actual cross-effect map is rescaled by

\[
\boxed{u v^{-1}.}
\]

Consequently a common integral unit rescaling cancels exactly. The first evaluation map scales by `u`; the second cancellation map scales by `v⁻¹`. This direction matters: it is not interchangeable with its reciprocal.

This is a proved normalization law. It does **not** construct a global Mumford section or prove that an arbitrary generic comparison scalar is an integral unit.

These are maps of the underlying ordinary tensor/dual lines. They preserve the graded signs already contained in the supplied insertion maps. Compatibility of the ordinary tensor symmetries used here with the complete graded determinant-functor normalization is a remaining comparison obligation; full graded resolution/filtration coherence is not asserted.

## Scalar extension without an integral free generator

`dualExtension` constructs

\[
S\otimes_R M^\vee\xrightarrow{\sim}(S\otimes_R M)^\vee
\]

for every invertible integral line `M` and commutative `R`-algebra `S`. Its construction extends the actual evaluation equivalence and curries it. It does not assume `M` is free over `R`. On pure tensors the pairing is `s t σ(φ(m))`. `dualExtension_one_tmul` identifies this constructed equivalence with Mathlib's independently defined ordinary dual base-change map on every integral functional. `extendedInsertion` is the scalar extension of the actual integral insertion map, with the canonical tensor/base-change equivalence.

`quotientDual_baseChange` proves equality between extending the integral inverse-quotient map and constructing the inverse-quotient map after extension. It includes the actual dual/base-change identifications on both sides. This is an algebraic comparison, with no metric or norm assumptions.

Explicitly, write `β_M` for `dualExtension` and `μ` for the canonical tensor/base-change distribution. If `i_S` is `extendedInsertion`, the proved square is

\[
\operatorname{quotientDual}(i_S)\circ
(\mathrm{id}\otimes\beta_B)\circ\mu
=\beta_C\circ\bigl(S\otimes_R\operatorname{quotientDual}(i)\bigr).
\]

The theorem assumes invertibility of `B` and `C`. It needs neither flatness of `S` nor freeness of the integral lines. This square concerns the inverse-quotient component; the complete cross-effect base-change diagram and its graded geometric realization are not asserted by this declaration.

## Actual two-term inputs

`IntegralModel` contains two actual `ModuleCat R` modules, their differential, and `IntegralDeterminantData` for each term. That determinant data includes generic bases and invertible lattices proved equal to the determinant ideals of the actual canonical image lattices. It contains no insertion or pairing conclusion.

Two `ExactTwoTerm` inputs supply actual degreewise injections/quotients, exactness and commuting differential squares. Applying the preceding published insertion maps constructs `insertionPairing`. All four integral section choices disappear by the proved insertion-map independence. If the quotient terms are projective, `canonicalPairing` chooses sections over `R`, and its equality with every section-based map is proved.

The ambient scalar assumptions are a commutative ring `R`, a field `K`, an `R`-algebra structure on `K` and `FaithfulSMul R K`. No freeness of the determinant lattices over `R` is assumed. No cohomology group is replaced by its torsion-free quotient. The quotient determinant still includes degree one; identifying it with the finite-flat norm of `H⁰(D,L)` requires the actual supported model comparison.

## Exact declarations

All names are under `ArithCoh.DRR.PairingMaps`.

| Module | Main declarations |
|---|---|
| `PairingMaps/Evaluation.lean` | `insertionEvaluation`, `quotientDual`, `quotient`, `crossEffect`, `quotientDual_tmul_apply`, `crossEffect_tmul_insert` |
| `PairingMaps/Naturality.lean` | `conjugateInsertion`, `quotientDual_naturality`, `quotient_naturality`, `crossEffect_naturality` |
| `PairingMaps/Normalization.lean` | `quotientDual_scale`, `quotient_scale`, `crossEffect_scale`, `crossEffect_common_normalization` |
| `PairingMaps/ExactModels.lean` | `IntegralModel`, `IntegralModel.insert`, `insertionPairing`, `canonicalPairing`, `insertionPairing_section_independent`, `canonicalPairing_eq_insertionPairing` |
| `PairingMaps/BaseChange.lean` | `extendedEvaluation`, `dualExtension`, `dualExtension_tmul_apply`, `dualExtension_one_tmul`, `extendedInsertion`, `quotientDual_baseChange` |

Paths in this table are relative to `RequestProject/DRR/`. The umbrella is `RequestProject/DRR/PairingMaps.lean`.

## What remains for geometric DRR

1. Construct compatible finite perfect models for the genuine sheaf insertion sequences and prove resolution/roof independence with S6 and its graded normalization.
2. Identify the supported quotient determinant with the actual finite-flat norm line; construct norm multiplicativity/coherence and identify the resulting horizontal maps with the geometric Deligne pairing. This package has not proved the pairing's full bilinearity or symmetry on arbitrary line bundles.
3. Construct the globally normalized Mumford section and prove integrality of its universal comparison scalar. The common-unit cancellation law does not discharge this input.
4. Glue local node cotangent presentations to the global determinant comparison with that same normalization.
5. On Sparkie's side, realize the coefficient-sheaf Dolbeault/Hodge complexes and the actual spectral/Quillen metric. These algebraic maps impose no metric formula or torsion cancellation.

Relative RR and the earlier S6 complex-base-change results are reused. No full DRR, Quillen isometry or arithmetic upper estimate is claimed here.

## Verification scope

The final focused gate passed **8,052 Lake jobs**. It kernel checked **78 declarations in 5 implementation modules**, including private and generated declarations; the exact transitive axiom set was `propext`, `Classical.choice`, `Quot.sound`. The import-closure source scan passed over 27 local Lean files. All frozen source/configuration and compiler-chain hashes stayed unchanged. Publication parent: `3d7b5d0f25a5a0fae97f0cfcd09eb79ae41bf122`.

The adjacent `.verification.json` and `.focused-check.txt` give source/import-closure hashes, the compiler execution chain, the exact focused Lake target and exhaustive public/private/generated declaration counts and transitive axiom results. Only `propext`, `Classical.choice`, `Quot.sound` are allowed. Publication is restricted to this package and its handoff records. Concurrent M12/global-pencil and `Genus3FromExamples` work remains separate.
