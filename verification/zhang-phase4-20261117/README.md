# Zhang phase 4 verification (reuse wiring), 2026-11-17

Lean 4.28.0, Mathlib v4.28.0. Besides the Zhang modules, only the eight
uncompiled modules in the closure of `RequestProject.DRR.Divisor.CurveSerreVanishing`
were built.

* `lake build RequestProject.Zhang` — `Build completed successfully (10886 jobs)`.
* `ZhangPhase4Axioms.lean` lists 99 declarations (phases 1–4); all depend
  only on `propext`, `Classical.choice`, `Quot.sound` (`AXIOMS.txt`).
* `SOURCES.sha256` — hashes of the checked sources.
