# Zhang phase 2 verification (branch `zhang/phase1`)

Lean 4.28.0, Mathlib v4.28.0. Files were checked with `lake env lean`, and
`lake build RequestProject.Zhang` was run (only Zhang modules rebuilt; the
FaltingsRR closure was already built in phase 1).

* Milestone 1 (2026-11-17): Lemma 4.3 on actual fibres, fibre Stacks inputs,
  general Lemma 5.1. `lake build RequestProject.Zhang` — `Build completed
  successfully (10870 jobs)`. `ZhangPhase2Axioms.lean` lists 68
  declarations; all depend only on `propext`, `Classical.choice`,
  `Quot.sound` (`AXIOMS.txt`).
* Milestone 2: Theorem 1.5 assembly and Theorem 1.3 from 1.5.
  `lake build RequestProject.Zhang` — `Build completed successfully (10872 jobs)`;
  76 declarations audited, all `[propext, Classical.choice, Quot.sound]`.
* Milestone 3: local sup-norm vs `L²` bound. `lake build RequestProject.Zhang`
  — `Build completed successfully (10873 jobs)`; 80 declarations audited, all
  `[propext, Classical.choice, Quot.sound]`.
* `SOURCES.sha256` — hashes of the checked sources.
