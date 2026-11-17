# Zhang phase 1 verification, 2026-11-16 (branch `zhang/phase1`)

Base: `origin/codex/mumford-branch` (Deligne branch) at 6b8824497, with the
five Zhang commits of `origin/zhang/branch` cherry-picked.

* Toolchain: Lean 4.28.0, Mathlib v4.28.0 (pinned, identical manifest);
  Mathlib built from source in this container (binary cache host blocked).
* Re-audit of the ported Zhang work: `lake build RequestProject.Zhang`
  succeeded (3378 jobs) and `verification/zhang-20261028/ZhangAxioms.lean`
  printed exactly the recorded `AXIOMS.txt` (identical after sorting).
* Milestone 1 (adapter, Kronecker, smooth-metric algebra):
  `lake build RequestProject.Zhang` — `Build completed successfully (3388 jobs)`;
  `lake env lean verification/zhang-phase1-20261116/ZhangPhase1Axioms.lean`
  — output in `AXIOMS.txt`: all 36 listed declarations depend only on
  `propext`, `Classical.choice`, `Quot.sound`.
* Milestone 2 (smooth metrics on the actual fibres, Theorem 2.1 algebra):
  `lake build RequestProject.Zhang` — `Build completed successfully (4518 jobs)`;
  the axiom file now lists 43 declarations, all depending only on
  `propext`, `Classical.choice`, `Quot.sound` (`AXIOMS.txt`).
* Milestone 3 (instances on the actual Faltings pairing, Stacks inputs): the
  FaltingsRR closure needed by `FaltingsInstances.lean`/`StacksInputs.lean`
  was built from source (`lake build FaltingsPrincipalIsoGerm
  FaltingsRRCorollaryClosed FaltingsHodgeTheorem4Closed FaltingsHodgeIndex
  FaltingsIfaceModuli FaltingsRRFibreDivisorHodge FaltingsRRPublicNamesUnfold`
  — `Build completed successfully (10852 jobs)`, across one container
  restart); then `lake build RequestProject.Zhang` —
  `Build completed successfully (10867 jobs)`; the axiom file lists 52
  declarations, all depending only on `propext`, `Classical.choice`,
  `Quot.sound` (`AXIOMS.txt`). The Stacks inputs are `Prop` definitions used
  only as hypotheses; they add no axioms.
* `SOURCES.sha256` — hashes of the checked sources.

This is a focused check of the Zhang modules and their imports, not a full
repository build.
