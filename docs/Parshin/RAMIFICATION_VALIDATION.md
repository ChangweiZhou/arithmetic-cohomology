# Ramification validation — open-disk correction

Local branch: `codex/parshin-ramification`, based on the earlier committed
Parshin checkpoint `06e102e4a882c75f670bc0881a2f04b37055384e`.
The original ramification checkpoint `3869c11` was published. This follow-up
corrects its disk-boundary interface and is validated before publication on
the same branch. The paused universal attempt remains outside the checkout
and unpushed.

- Full `/Users/pencilbard/.elan/bin/lake build`: passed, **8654 jobs**.
- Standalone `lake env lean RequestProject/Parshin/Ramification/Audit.lean`:
  passed; **162 theorem declarations** audited.
- Every reported dependency belongs to `{propext, Classical.choice, Quot.sound}`.
  No `sorryAx`, new postulated axiom, or `native_decide` was used.
- Static scan of all eight new Lean files: no `sorry`, `admit`, `axiom`,
  `opaque`, `constant`, or `native_decide` declaration/token.
- `git diff --check`: passed.
- Copied manuscript is byte-identical to the supplied Downloads file.
- Toolchain: Lean **4.28.0**, pinned Mathlib **v4.28.0**.

Proof source hashes: `RAMIFICATION_PROOF_HASHES.json`.
Kernel dependency output: `RAMIFICATION_AXIOMS.txt`.
Full build log is preserved at
`/Users/pencilbard/Documents/arithmetic-cohomology-open-disks-build.log`.

The corrected interface requires only `DifferentiableOn` on the open disks.
`holomorphic_smaller_disk` proves the closed-disk assumptions on strict
subdisks, and `four_sheet_disk_mass_open` proves exhaustion against a fixed
mass bound. The scalar block exhausts both disks simultaneously and takes
the limit of its explicit polynomial lower bound. No full-radius boundary
continuity or full-radius energy integrability is assumed. The exact height
and BMY constants are unchanged.

These checks validate the formal statements and their proofs. They do not
instantiate the arithmetic geometry interfaces or prove the remaining
manuscript-specific bridges listed in `RAMIFICATION.md`. In particular,
the Ciani-product specialization is not yet a theorem identifying that
product with the ternary discriminant.

The build reports tactic/style linter warnings, including unused parameters
of zero tensor tables and redundant fallback tactics. It reports no build
errors. Earlier committed proof sources and their validation records remain
unchanged except for the public umbrella import and documentation links.
