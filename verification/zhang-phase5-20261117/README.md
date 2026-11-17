# Zhang phase 5 verification, 2026-11-17

Lean 4.28.0, Mathlib v4.28.0. Besides Zhang modules, only
`RequestProject.Mumford.SheafTensorSymmetry` (one module) was built.

* Milestone 1 (divisor-sheaf additivity, Theorem 4.1 on the surface):
  `lake build RequestProject.Zhang` — `Build completed successfully (10889 jobs)`;
  107 declarations audited, all `[propext, Classical.choice, Quot.sound]`.
* Milestone 2 (transport of `A = c₁(h)/deg` to the atlas of `O_X`; also built
  `RequestProject.Archimedean.XSigmaLineHolAtlas`, one module):
  `Build completed successfully (10892 jobs)`; 115 declarations audited, all
  `[propext, Classical.choice, Quot.sound]`.
* Milestone 3 (unconditional sup-norm vs `L²` bound): `lake build
  RequestProject.Zhang` succeeded; 117 declarations audited, all
  `[propext, Classical.choice, Quot.sound]`.
* Milestone 4 (Theorem 2.2 in `λ` form): `Build completed successfully (10894 jobs)`;
  120 declarations audited, all `[propext, Classical.choice, Quot.sound]`.
* Milestone 5 (hyperplane twists, Serre vanishing for hyperplane multiples):
  `Build completed successfully (10895 jobs)`; 123 declarations audited, all
  `[propext, Classical.choice, Quot.sound]`.
* Milestone 6 (rank growth): `lake build RequestProject.Zhang` succeeded; 124
  declarations audited, all `[propext, Classical.choice, Quot.sound]`.
* Milestone 7 (local removable singularity): `Build completed successfully
  (10897 jobs)`; 127 declarations audited, all `[propext, Classical.choice, Quot.sound]`.
* `SOURCES.sha256` — hashes of the checked sources.
