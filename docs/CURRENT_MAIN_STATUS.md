# Current main status and evidence

Snapshot: 2026-10-12, main at
[`93fa15d479e71e50c91451446ac68c7c04ec8de5`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/93fa15d479e71e50c91451446ac68c7c04ec8de5).
This page is a navigation update, not a new compilation report.

## Start here

- [Current workflow](CURRENT_WORKFLOW.md): publication, current-branch refresh,
  bounded cleanup, then coordinated proof development.
- [October 11 integration ledger](Integration/DRR_WHOLE_REPOSITORY_SWEEP_2026-10-11.md):
  the current integrated proof scope, validation record and mathematical boundary.
- [Original S4/C7 checkpoint](S4_C7_CHECKPOINT4.md): arithmetic-curve H0/H1 finiteness
  under its stated projective arithmetic-curve hypotheses.

## Published checkpoints

The first October 11 integration selected 452 changed Lean sources with matching
successful Lake traces and a checked local dependency closure. Four subsequent
checkpoints added focused theta, insertion, circle-energy, canonical-evaluation
and area-anchor results. The exact selected sources, hashes, exclusions and
verification limits are recorded separately:

1. [Initial checked subset](Integration/DRR_CHECKED_SUBSET_2026-10-11.json).
2. [Finite theta Gaussian identities](Integration/DRR_CHECKED_SUBSET_2026-10-11_SECOND.json).
3. [Theta Schur and scalar circle energy](Integration/DRR_CHECKED_SUBSET_2026-10-11_THIRD.json).
4. [Insertion scalar defect and real disk energy](Integration/DRR_CHECKED_SUBSET_2026-10-11_FOURTH.json).
5. [Canonical point evaluation and area anchor](Integration/DRR_CHECKED_SUBSET_2026-10-11_FIFTH.json).
6. [Recovered affine Kähler normalization sources](Integration/RECOVERED_AFFINE_KAEHLER_2026-10-12.json).

The recovery checkpoint contains two producers and one direct audit whose exact
source bytes match their earlier accepted hashes. The original raw logs and
compiled artifacts were unavailable after the workspace reset; the receipt
states this explicitly. These sources were not recompiled during recovery.
Unrecovered or dependency-incomplete local work is not included in this checkpoint.

## What these records establish

The integration ledger distinguishes the actual integral unit/canonical Serre
determinant equivalence from the generic Mumford section. It also distinguishes
local node, quotient and Cartier algebra, and the analytic Green/Wentworth
ingredients, from the remaining global section, order and metric comparisons.
The original hypotheses remain visible in the source declarations.

The full repository build remains incomplete. Focused checks and axiom reports
cover their listed source versions and endpoints; they do not certify every
module on main. The integrations and recovery checkpoint do not establish an
end-to-end arithmetic DRR theorem.

## Reading older documents

The dated October 10 integration reports and earlier proof-architecture notes
remain useful history. Their old implementation order and intermediate gap
lists are not a substitute for the current ledger or source declarations.
Use the linked receipts when deciding whether a result is checked, published,
conditional on additional input, or still excluded.
