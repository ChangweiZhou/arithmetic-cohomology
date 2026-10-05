# Validation record

Verified 2026-10-05T02:16:33.141392+00:00.

- Repository: `/Users/pencilbard/Documents/arithmetic-cohomology`.
- Base: published Sparkie branch `iteration-10-sparkie-s6-serre-lambda`, commit `b2bf2ef0cf9713f88bcd861da59aa004baee89a3`; re-fetched before completion and still current.
- Sync PR: https://github.com/ChangweiZhou/arithmetic-cohomology/pull/8 (draft, base `main`).
- Delivery branch: `codex/parshin-bmy`; no merge performed.
- Toolchain: `leanprover/lean4:v4.28.0`, repository-pinned Mathlib v4.28.0.
- Baseline Sparkie `lake build`: **passed, 8628 jobs**.
- Final `lake build` including all Parshin modules: **passed, 8646 jobs**, exit 0.
- No new Parshin build warnings or errors.
- All **129** added theorem axiom lists were checked against the whitelist `propext`, `Classical.choice`, `Quot.sound`. No extra axiom dependency was found. See `AXIOMS.txt` and `RequestProject/Parshin/Audit.lean`.
- Source scan of the new Lean files: no `sorry`, `admit`, `axiom`, `opaque`, or `constant` declaration.
- All three copied TeX files match the user-provided originals. The refinement zip contains the identical refinement TeX; see `SOURCE_HASHES.json`.
- The source scripts and source-document instructions were not executed as task instructions.
- Development/check order: primitive multipoint comparison; original Frey coefficient 23; model/adaptive refinement to coefficient 5; skeletal refinement to coefficient 2.

These are proofs from the explicit standard inputs documented in `README.md`. This validation does **not** establish their geometric realization as an end-to-end arithmetic-curve formalization, which the user postponed.

Full build log: `/Users/pencilbard/Documents/arithmetic-cohomology-parshin-build.log`.
Baseline build log: `/Users/pencilbard/Documents/arithmetic-cohomology-sparkie-sync-build.log`.
