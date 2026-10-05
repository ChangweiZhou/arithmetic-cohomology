# S6 complete at the fixed chosen embedding

2026-10-05 UTC. Final checked S6 tranche extending `545295522e1f38385b537dff5b6118bc0b7642fd`.

**All required S6 proof gates are checked for the fixed chosen embedding.** The actual integral canonical Serre map, model/cover coherence, line-morphism naturality, and actual canonical P¹/O(n) normalization are now linked by checked statements. This final tranche closes the P¹ gate left open in the preceding checkpoint.

## Precise scope and hypotheses

The retained [canonical endpoint report](S6_CANONICAL_MAP_NATURALITY_2026-10-05.md) records `SERRE_lambda`, the actual integral determinant-line isomorphism induced by the original geometric residue trace, with equality to the chosen-model map and independently recomputed geometric determinant. Its earlier “P¹ open” status is superseded by this report. Geometric trace and inverse naturality cover all original line-sheaf morphisms. Determinant-line and finite-model-family naturality are for line-sheaf isomorphisms. The chosen finite-model/basis and affine-cover comparison statements retain actual differentials. `SERRE_lambda_inverse_evaluation` is the original inverse-line sheaf-tensor evaluation compatibility.

The final declarations are:

1. `ArithCoh.SerreLambda.p1CanonicalFiniteTrace_harmonic`: for any field `K` with `NumberField K`, every `n : ℤ`, and `hL : LocallyRankOne (PNTwist (𝓞 K) 1 n)`, the actual original finite trace comparison is two-term homotopic to the composite of original source harmonic dual coordinates, the residue-defined harmonic trace, and original target harmonic coordinates. The theorem supplies `Nonempty (TwoTermHomotopy ...)`; a desired trace square or homotopy is not a premise.
2. `ArithCoh.SerreLambda.p1CanonicalSerreLambda_harmonic_normalization`: under precisely those assumptions and arbitrary integral determinant data for the source/target finite model terms and the four harmonic modules, the actual canonical integral line map transported to the original complementary monomial/residue coordinates equals the raw reversal-dual map, with scalar exactly **+1**. No positivity, nonvanishing or excluded-twist hypothesis occurs. In particular `n = −1` is included.

The second statement is an equality of actual integral line maps before Picard classes. Specializing its determinant data gives the official `SERRE_lambda`; the retained exact canonical alias and model/cover/basis recovery theorems identify the other choices. Original Laurent residue pairings and complementary monomial Kronecker formulas fix the normalization; original inverse-line evaluation and actual twist multiplication fix the target frames. The proof supplies the geometric trace homotopy internally, then uses integral determinant homotopy invariance. It does not rationalize or discard cokernel torsion.

The [exact normalization source](../RequestProject/SerreLambda/P1CanonicalSerreLambdaNormalization.lean) gives every determinant-data type and explicit transport witness. The [finite trace source](../RequestProject/SerreLambda/P1CanonicalHarmonicTrace.lean) gives the actual homotopy target. The successful [named audit output](../verification/focused-runs/P1CanonicalSerreLambdaNormalizationAudit-20261005T230708.log) records both checked types and closures.

## Compilation and named axiom closures

This final tranche adds exactly **30 implementation modules and one audit module**, all new paths, selected as the unpublished dependency closure of the accepted final audit relative to the parent. Each of the 31 source/receipt/log tuples has a successful terminal guarded focused check, matching current source, all recursive project/configuration inputs and emitted artifacts. Receipt bytes and successful log bytes are published unchanged; compiled binaries are not published. All 474 unchanged final-audit inputs match blobs in the parent tree; all 505 total inputs were independently checked.

The final audit completed at **23:07:58 UTC on 2026-10-05**, exit code 0, after 50.253 seconds, with peak RSS 5,858,742,272 bytes under the explicitly approved pinned 6 GiB / 180-second audit profile. Its source SHA-256 is `4609a156209c9089a27871cc748eb622e231384c071cc16b4c810a14eab6fc49`; successful receipt SHA-256 is `3b44e534f9c2fa63f634b6b06d127a7275254fb9b464363fe85adc1bb5d3b743`; log SHA-256 is `e73ec77f1fef144f7619684b079b5414ff93f5bde03dfc1563ecc7cb129150ca`.

Both final named closures are exactly `propext`, `Classical.choice`, and `Quot.sound`. The preceding 15 canonical closures are retained unchanged, and their source/input/artifact/evidence hashes were rechecked. The [final verification manifest](../verification/S6_FINAL_CHECKPOINT_2026-10-05.json) names all 17 canonical-plus-final endpoints, binds each of the 31 new accepted tuples to exact hashes, and records the retained regression evidence. Earlier model/cover and foundational audit evidence remains preserved in the parent history.

No compiler or named audit was rerun while preparing publication. **No fresh full-repository build has run or is claimed.** The historical 8628-job Lean 4.28.0 build through `b2bf2ef0cf9713f88bcd861da59aa004baee89a3` is historical evidence only.

## Retained regressions and boundaries

- Actual two-column `X0 : O(-3) → O(-2)` trace/Čech regressions remain unchanged.
- `[O --2--> O]` universal-coefficient and ordinary/shifted-dual torsion regressions remain unchanged, with the original torsion audit evidence retained.
- Integral determinant identity, composition and sign/dual normalization regressions remain retained at their checked revisions.
- The S5C Picard-class result is retained as a regression only; it does not replace the actual line-map normalization proved here.

All statements are at the **fixed chosen embedding**. This checkpoint makes no S7 embedding-independence, Deligne-pairing, MUM/DRR variation, broad Pⁿ or post-S6 claim. Every parent blob, including other active project work, is preserved. The PR remains open, draft and unmerged; main is unchanged.

## Resource record

This publication uses bounded staging and small content-addressed API batches, with no compilation, archives or cache copies. A prior harmonic-trace terminal write temporarily exceeded the math allocation cap by 2,355,200 bytes; this was recorded and corrected by verified retirement of redundant ZIPs. Mathematical source and kernel checks remain valid. Current bounded publication preflight is separate evidence and is not a claim of retrospective global budget compliance.
