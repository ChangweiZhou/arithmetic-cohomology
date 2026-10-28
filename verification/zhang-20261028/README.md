# Zhang branch verification, 2026-10-28

* Toolchain: Lean 4.28.0, Mathlib v4.28.0 (pinned in `lake-manifest.json`);
  Mathlib built from source in this container (binary cache host blocked).
* `lake build RequestProject.Zhang` — `Build completed successfully (3378 jobs)`.
* `lake env lean verification/zhang-20261028/ZhangAxioms.lean` —
  output in `AXIOMS.txt`: every listed theorem depends only on
  `propext`, `Classical.choice`, `Quot.sound`.
* `SOURCES.sha256` — hashes of the checked sources.

This is a focused check of the Zhang modules and their imports, not a full
repository build.
