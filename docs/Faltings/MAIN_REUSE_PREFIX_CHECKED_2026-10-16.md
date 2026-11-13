# Existing Main reuse: checked prefix through actual-kernel finite presentation

2026-10-16. Source-only checkpoint on `codex/faltings-branch`, based on
`5d51ed869278b2ad254aa1ea124de39bf89f4a7b`.

This restores and revalidates existing coherent Main proof bodies. It is not a
claim to have discovered new theorems or completed the projective cohomology or
Faltings Riemann–Roch endpoints. Exact source bytes, successful terminals and
axiom logs are bound in the [receipt](verification/MAIN_REUSE_PREFIX_RECEIPT_2026-10-16.json).

## Accepted focused scope

1. Homogeneous fractions and the canonical PNTwist fraction adapter preserve
   actual localization values, restrictions and frame independence: 2 producers,
   58 audited declarations.
2. Finite canonical twist sums and section-span surjectivity: 2 producers,
   13 audited declarations.
3. Actual localization helpers and the projective twist Čech/derived comparison:
   2 producers, 12 audited declarations.
4. Laurent Čech contracting homotopy and genuine localization embedding:
   2 producers, 50 audited declarations.
5. Genuine Laurent Čech comparison and literal projective structure-map scalar
   action: 2 producers, 37 audited declarations.
6. Section, affine-open and finite twist-sum epimorphisms, with their genuine
   quasicoherence and spanning hypotheses: 3 producers, 7 audited declarations.
7. Constructed finite twist presentations and Noetherian actual-kernel
   finite-presentation closure: 3 producers, 7 audited declarations.

In total: 16 focused producers, 7 audits, 184 audited declarations. Every reported
axiom is among `propext`, `Classical.choice`, and `Quot.sound` (some declarations
use fewer or no axioms). Four already-accepted prerequisites absent from the
parent branch are included unchanged: `StandardGeneratorsCore`,
`AffineFiniteSectionsCore`, `LocalFinitePresentationCore`, and
`CoherentRestrictionCore`. Their original successful producer terminals and logs
are recorded separately; no fresh standalone audit of these four is claimed.
The 102-file source closure is resolved; 75 byte-identical parent sources are
not reuploaded. Exactly 27 Lean files change.

## Preservation and the one-line repair

The [exact source diff](verification/MAIN_REUSE_PREFIX_SOURCE_DIFF_2026-10-16.diff)
shows all 27 Lean-file changes against the parent. Existing proof bodies are
retained, with narrowed imports and reuse of already-accepted declaration owners.
In `PNStructure`, `pnStruct` and `pnBase` remain owned by `StandardCechCoverCore`.
The affine-kernel presentation and quasicoherence helpers likewise remain owned
by their accepted Core modules; these are not deleted mathematical results.

`FinitePresentationConstruction` and `AffineKernelPresentations` succeeded in
the resumed prefix. Its first `KernelClosure` attempt failed because the direct
`CoherentRestrictionCore` import was missing. Adding that one import succeeded,
and the unchanged seven-declaration audit then succeeded. The failed source is
not included. The repair receipt SHA256 is
`5a9cd743bb7bf28ad8a38e7dea941a9074705252647c1d79fd802b810cae8387`.

The [success evidence](verification/MAIN_REUSE_PREFIX_SUCCESS_EXCERPTS_2026-10-16.txt)
contains complete audit output and explicitly labeled selected compiler-success
lines. The receipt hashes the complete original logs. Preparing this packet made
no compiler calls and did not inspect or include compiled artifacts. The original
accepted receipts contain the prior artifact bindings. No whole-branch build or
CI acceptance is implied.

## Still open

- Current validation of the actual projective cohomology finite-module endpoint,
  including the remaining twist-cohomology/finite-resolution joins.
- Actual finite H0 and H1 on the proper original vertical component, with the
  literal intrinsic residue-field scalar action; H1 is not assumed zero and
  the constants-field degree is not assumed one.
- Native vertical insertion/exact-row, cycle-length/residue-degree, Euler,
  determinant/metric, adjunction, and full arithmetic Riemann–Roch attachments.

PNTop/PNH0 candidates, separate donor-transfer work and all later finite-resolution
candidates are excluded. Historical later U/uncompiled ledgers remain unchanged.
The held native insertion/TwistTensorCore work and unrelated branches are outside
this checkpoint. No secrets, compiled artifacts or unfinished proof candidates
are in the publication payload.
