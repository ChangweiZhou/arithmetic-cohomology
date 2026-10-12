# DRR repository integration, 2026-10-11

Status: checked subset published; full repository build remains incomplete. This document does not certify a successful full build.

## Selection

The sweep compares all fetched remote branches with main at `bfffb766`. It preserves the four previously unpushed main formalizations and merges current upstream main. The integral Serre determinant restart (`92912d33`) is merged with history. The Jorgenson merge (`4a47bd26`) is retained locally pending the corrected Gaussian proof check. New non-Parshin proof modules from DRR (`f4af7e5a`), Faltings (`41684ee4`), and Wentworth (`440808cb`) are selected additively, with exact source provenance in the accompanying JSON. This avoids historical branch changes that would remove newer main proofs.

Mumford supplies no additional non-Parshin modules at this snapshot. Reverse Jorgenson equals main. Specialized Parshin family and stress modules remain on the Parshin branch; the earlier main formalizations are preserved.

## Proof boundary

The actual integral Serre determinant equivalence concerns the unit/canonical determinant pair and does not construct the generic Mumford section. The node determinant, quotient determinant and finite Cartier work supplies local algebra. The section bridge still requires a genuine section, its orders and the metric comparison. The Wentworth and Green-function additions supply analytic ingredients, with their hypotheses retained. These integrations do not prove arithmetic DRR.

## Validation

The library glob is `RequestProject.+`, so the requested full `lake build` checks every project module in the dependency graph, including modules outside focused DRR targets. The compiler is genuine Lean 4.28.0. A temporary launcher limits concurrent processes and forwards all compiler arguments unchanged; it does not alter proof checking.

The first full pass exposed previously uncompiled code as well as old main failures. Repairs include public declaration visibility, missing imports, updated APIs, explicit universes and scalar types, corrected quotient-map and inequality proof steps, and the missing delimiter in the actual node coordinate map. The obsolete universal degree counterexample is retained as a regression against an explicitly named legacy universal interface; the corrected scoped main interface remains unchanged.

At the user’s request, a dependency-closed subset of 452 changed Lean source files is published now. Each selected source matches a successful Lean 4.28.0 Lake trace; its local imports satisfy the same check, and its compiled object has no direct `sorryAx` reference. Exact file hashes and exclusions are in `DRR_CHECKED_SUBSET_2026-10-11.json`. The broader selection JSON describes the planned sweep, not a claim that every candidate is published.

The full passes exposed additional failures and were interrupted for repairs and checkpoint publication. The second reached 11,891/11,940 jobs with 41 reported failures; many were subsequently repaired and passed focused checks. Three apparently successful modules also carried real `sorryAx` dependencies caused by local metric-instance elaboration; they and their consumers are excluded pending clean checks. The full build must still be rerun against the repaired tree. Completed checked results are preserved; no unfinished theorem is reported as proved.

## Second checked checkpoint

A subsequent source-hash and dependency-closure scan admits the corrected finite theta Gaussian identities. This module compiled with genuine Lean 4.28.0 (163 seconds), with current-source hash matching its successful trace and no direct `sorryAx` reference. Its finite factorization uses the explicit finite-product sum identities. The Schur module and pending metric-instance repairs remain excluded. The actual insertion module is also excluded: an apparently successful check had a native suggestion-metadata export panic, and its mitigation still needs a fresh check and axiom audit. This checkpoint does not certify a successful full repository build. Exact source hashes are recorded in `DRR_CHECKED_SUBSET_2026-10-11_SECOND.json`.

### Third checked checkpoint

Published the finite theta Schur estimates and actual scalar circle radial-energy module after their focused checks passed on current sources, with matching Lake hashes, no direct `sorryAx`, and checked local dependency closure. The insertion module is withheld pending its final recursive axiom audit. The full repository build remains incomplete; this checkpoint does not establish DRR. Details: `DRR_CHECKED_SUBSET_2026-10-11_THIRD.json`.

### Fourth checked checkpoint

Published actual insertion scalar-defect results and the repaired smooth scalar real disk-energy bound after clean focused builds and six recursive axiom checks, all limited to the standard three axioms. Insertion has a narrowly scoped suggestion-index metadata exclusion for the explicitly audited tensor theorem; its kernel proof remains checked. The full build is still incomplete. Details: `DRR_CHECKED_SUBSET_2026-10-11_FOURTH.json`.

### Fifth checked checkpoint

Published the actual canonical-section point evaluation and scalar area-anchor modules after clean focused builds and a shared-state recursive kernel audit of seven declarations. Explicit curve, partition and metric parameters remove hidden elaboration holes. The union of axioms is exactly the standard three. The full build remains incomplete. Details: `DRR_CHECKED_SUBSET_2026-10-11_FIFTH.json`.
