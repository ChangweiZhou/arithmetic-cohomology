# Zhang phase 3 verification (branch `zhang/phase1`), 2026-11-17

Lean 4.28.0, Mathlib v4.28.0; only Zhang modules were rebuilt.

* `lake build RequestProject.Zhang` — `Build completed successfully (10876 jobs)`.
* `ZhangPhase3Axioms.lean` lists 93 declarations (phases 1–3); all depend
  only on `propext`, `Classical.choice`, `Quot.sound` (`AXIOMS.txt`).
* `SOURCES.sha256` — hashes of the checked sources.
