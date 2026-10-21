# Summary of changes for run 980ae754-fe47-4a6d-8242-66badfe21f53
Stage 1 is **not complete**. I made one piece of progress on Gate A and narrowed its last open step to a single precise statement. Gates B–D were not advanced. Corollary 3.12 and ABC are still unproved, and Gate E (E1/E2) and the ABC transfer (F) were not touched.

**Builds and checks in this workspace**
- At the start only Mathlib had been built. One `lake build` built the 23 project and package modules that the Gate A source closure needs. It finished successfully (9779 jobs, no errors).
- `python3 verification/source-faithful-restart/build_worker_closure.py ActualOriginalThetaConstructedMarkedPath ActualOriginalThetaDecompositionValuation` then compiled all 114 worker modules one at a time, exiting 0. This includes the existing marked-path and tempered-decomposition results, so they now compile here too.
  - My first run of that command hit a shell timeout after 58 modules had compiled, with no failure. A rerun compiled the other 56. The per-module output of those first 58 is therefore not in the saved log.
- Axiom check (`stage1-20261020b/Stage1bAudit.lean`, output in `Stage1bAudit.log`, exit 0): all 11 key results, old and new, use only `propext`, `Classical.choice` and `Quot.sound`.
- Source scan (`closure_audit.py` → `closure-audit.json`): the full closure of 216 files (114 worker, 102 `Iut`) contains no `sorry`, `admit`, `axiom` or `implemented_by`. The JSON lists the sha256 of every file.

**New results, all proved**
- `workers/shifts-she/ValuationConjugacy.lean` (uses only Mathlib, sha256 `fa82d7a2…`): in a Galois extension \(\Omega/E\), even an infinite one, two valuation rings with the same restriction to \(E\) are conjugate under \(\mathrm{Gal}(\Omega/E)\). The file also has the supporting lemmas and a version that corrects an automorphism so it preserves a valuation.
- `workers/shifts-she/ActualOriginalThetaDecompositionValuation.lean` (sha256 `969a1cad…`):
  - `decompositionLift_iff` shows that `DecompositionLift` holds exactly when `CompositumStable` does. That is: each \(g\in G_K\) lifts over \(L_X\) to an automorphism that preserves the pinned valuation ring on the compositum \(L_X\cdot c(\bar K)\).
  - It follows that `CompositumStable` alone gives tempered arithmetic surjectivity and a full `ArithmeticProjection`, built from the constructed constants and restriction.

**What still blocks Gate A**
- The open statement is `DecompositionLift h27 D w`, equivalently `CompositumStable h27 D w` (files `ActualOriginalThetaTemperedDecomposition.lean` and `ActualOriginalThetaDecompositionValuation.lean`).
- The pinned tempered valuation is an arbitrary choice made in the tempered-fundamental-groups dependency (`Classical.choose`). The only thing known about it is how it restricts to the constants, and that does not decide whether `CompositumStable` holds. So neither statement can be proved for the pinned valuation.
- Closing this needs a change-of-base-point isomorphism for tempered fibre functors, which the pinned sources don't provide. With it, tempered surjectivity would follow from the étale section that is already proved.
- This one step blocks a genuine `ArithmeticProjection`, the tempered basepoint transport and lift, and the native comparison square.
- The other Gate A joint-witness items (H/Tate mark, canonical eta, standard cyclotomic identification, all-N evaluation) and all of Gates B–D remain open.

The full report, with commands, exit codes and hashes, is `verification/source-faithful-restart/stage1-20261020b/STAGE1_STATUS_20261021.txt`. Everything is committed and pushed in the existing project, and the Properties table is updated.