# Complete cross-effect scalar-extension comparison — 2026-10-08

Branch: `codex/parshin-ramification`. This extends the actual integral pairing checkpoint `11ce2e079e05060d0b3a5634ae229b9c9d6bfd24`. The adjacent verification receipt records the exact source hashes and publication parent.

## New mathematical result

Let `R` be a commutative ring and `S` any commutative `R`-algebra. For actual insertion equivalences

\[
i:A\otimes_R C\xrightarrow{\sim}B,
\qquad j:D\otimes_R F\xrightarrow{\sim}E,
\]

the existing integral cross-effect is

\[
X(i,j):(A\otimes_R B^\vee)\otimes_R(D^\vee\otimes_R E)
\xrightarrow{\sim}C^\vee\otimes_R F.
\]

The new theorem `crossEffect_baseChange` proves equality of actual linear equivalences

\[
\boxed{X(i_S,j_S)\circ\beta_{\rm source}
=\beta_{\rm target}\circ(S\otimes_R X(i,j)).}
\]

Here `i_S` and `j_S` are `extendedInsertion`: the scalar extensions of the supplied actual insertion maps, with the canonical tensor distribution. The source comparison is `crossEffectExtension`, combining tensor distribution and the constructed dual comparisons for `B` and `D`. The target comparison is `dualTensorExtension`, combining tensor distribution and the dual comparison for `C`. No comparison scalar or equality of maps is supplied as a hypothesis.

The full-square assumptions are `Module.Invertible R B`, `Module.Invertible R C`, and `Module.Invertible R D`. The other factors are arbitrary `R`-modules with the displayed actual insertion equivalences. There is no flatness assumption on `S` and no free integral generator. This is a statement about scalar extension of existing line isomorphisms; it does not assert that an arbitrary nonsplit exact sequence stays exact under nonflat scalar extension.

## Positive cancellation component

The preceding checkpoint already proved the inverse quotient square. The new `quotient_baseChange` supplies the other component:

\[
\operatorname{quotient}(i_S)\circ\beta_{A^\vee\otimes B}
=S\otimes_R\operatorname{quotient}(i).
\]

It assumes only invertibility of `A` besides the actual insertion equivalence. Its proof uses the integral insertion's surjectivity and its actual evaluation rule

\[
\operatorname{quotient}(i)(\phi\otimes i(a\otimes c))=\phi(a)c.
\]

Tensor induction proves the comparison on every vector, not just a chosen basis or determinant coordinate. The full square tensors this result with `quotientDual_baseChange`; both dual directions and the ordering of the factors remain explicit.

## Exact Lean declarations

All new declarations are in `RequestProject/DRR/PairingMaps/BaseChange.lean`, under `ArithCoh.DRR.PairingMaps`:

- `distribBaseChange_tmul`
- `tensorDualExtension`, `tensorDualExtension_tmul`
- `dualTensorExtension`, `dualTensorExtension_tmul`
- `quotient_baseChange`
- `crossEffectExtension`, `crossEffectExtension_tmul`
- `crossEffect_baseChange`

The exhaustive `PairingMaps/KernelAudit.lean` includes consumer checks of both new cancellation and full comparison declarations.

For the already constructed `IntegralModel.insert` or `canonicalInsert`, apply `crossEffect_baseChange` to those actual insertion maps. Their line invertibility instances supply the required hypotheses. Taking `S = ℂ` requires the relevant `R`-algebra structure on `ℂ`; the theorem then compares the full scalar-extended algebraic map with its reconstruction using complex dual evaluation.

## Precise remaining obligations

The ordinary-line cross-effect base-change square is now completed. These maps retain the graded signs in the supplied insertions; comparison of all ordinary tensor symmetries with the complete graded determinant-functor normalization remains open. Also still required are actual geometric perfect models and resolution independence, identification of the supported quotient with the finite-flat norm/Deligne pairing, the global Mumford section and integral normalization, and global-to-local node gluing. The Hermitian/Hodge/Quillen realization is Sparkie's analytic work and is not assumed or inferred from this algebraic square. No full geometric DRR or Quillen isometry is claimed.

## Verification

The final focused frozen-source gate passed **8,052 Lake jobs**. It kernel checked **93 declarations in 5 implementation modules**, including private and generated declarations. The exact transitive axiom set is `propext`, `Classical.choice`, `Quot.sound`. The source guard passed over 27 local Lean files. All frozen source/configuration and compiler-chain hashes remained unchanged. Publication parent: `d2011896daa943f21a8ec8feea91555ad44996ed`.

The adjacent `.verification.json` and `.focused-check.txt` record the exact target, source/import-closure hashes, compiler execution chain and exhaustive audit counts. This receipt certifies the focused package and import closure. It does not claim a full shared-tree build.
