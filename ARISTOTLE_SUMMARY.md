# Mochizuki status after supplied-source cleanup, 2026-10-21

Stage 1 is **not complete**. Corollary 3.12 and unconditional ABC remain unproved.
This cleanup reviews the existing branch at `e7d0c51102d8808168bc9e0cffe11f65a76c93c7`;
it performs no external proof-service communication and adds no mathematical proof.

## Latest supplied mathematical results

- `ValuationConjugacy.lean` proves conjugacy of valuation-subring extensions in a
  possibly infinite Galois extension, plus the automorphism-correction lemma.
- `ActualOriginalThetaDecompositionValuation.lean` proves
  `DecompositionLift ↔ CompositumStable`. Either premise suffices for the supplied
  construction of tempered arithmetic surjectivity and `ArithmeticProjection`.
- Neither premise is established. The development does **not** prove that either
  is necessary for surjectivity, or that either is impossible for the pinned valuation.
  Coherent actual-fibre transport or a proved analytic-fibre comparison are other
  open routes, not completed constructions.

## What the evidence covers

The supplied Stage1b report records a 114-worker build and eleven named axiom
checks. Its 216-source certificate matches 214 current sources. The exceptions
are the preserved import reductions in `Iut/Anabelian/Tempered.lean` and
`SourceThetaDataCarrier.lean`, each with a later successful local component
record. Those component checks do not constitute a fresh dependent-closure replay.
The original certificates, logs, and all Lean source bytes are preserved.

Current source/log reconciliation additionally confirms eleven successful local
components, with 64 named axiom prints using only `propext`, `Classical.choice`,
and `Quot.sound`. The tempered subset contributes 44 prints. The exact component
scope and pending current versions are in
`verification/source-faithful-restart/local-continuation-20261020/CHECKED_TEMPERED_SCOPE.txt`.
These are saved-check records, not new compiler runs during cleanup.

The checker now rejects empty/unknown targets, duplicate workers, and worker
import cycles. Cache reuse requires exact dependency/context keys, a successful
accepted record, and matching clean logs. The read-only audit selects records
chronologically, includes the valuation-conjugacy record, and does not count
hash-mismatched or failed components as completed. Focused regression tests are
recorded in `verification/cleanup-20261021/VALIDATION.json`.

## Still open

The rational-to-generic tempered-fibre bridge, coherent endpoint paths, native
comparison, and the remaining Gate A joint-witness conditions are unproved.
Gates B–D, the analytic identification, Gate E, and the unconditional ABC transfer
are not closed by these updates. Unchecked draft sources remain separate from
checked evidence; no draft is promoted by this cleanup.
