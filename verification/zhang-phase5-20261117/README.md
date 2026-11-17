# Zhang phase 5 verification, 2026-11-17

Lean 4.28.0, Mathlib v4.28.0. Besides Zhang modules, only
`RequestProject.Mumford.SheafTensorSymmetry` (one module) was built.

* Milestone 1 (divisor-sheaf additivity, Theorem 4.1 on the surface):
  `lake build RequestProject.Zhang` — `Build completed successfully (10889 jobs)`;
  107 declarations audited, all `[propext, Classical.choice, Quot.sound]`.
* `SOURCES.sha256` — hashes of the checked sources.
