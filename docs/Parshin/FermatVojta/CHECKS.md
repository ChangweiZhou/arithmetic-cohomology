# Verification: FermatVojta

- Pinned Lean/mathlib: **4.28.0**.
- Ordinary full default-target `lake --no-cache build`: **passed, 9503 jobs**.
  Valid existing Lake cache entries were reused. The receipt includes all
  **1477 repository Lean files plus the three build configuration files**;
  every recorded source hash stayed unchanged during the build and was
  independently checked afterward.
- Joint build contains both `FERMAT_VOJTA_KERNEL_PASSED` and
  `PRYM_CANONICAL_COVER_KERNEL_PASSED`. The peer owns the latter package;
  this commit stages only FermatVojta.
- Exhaustive FermatVojta kernel audit: **11 implementation modules,
  164 declarations**, including private/generated declarations; all are
  checked and their transitive axioms are exactly
  `propext`, `Classical.choice`, and `Quot.sound`.
- Separate source scan: **1477 files, passed**, no forbidden proof shortcuts.
- Compilation used the official pinned Lean, at most two actual compiler
  processes globally, each single-threaded. No validation mode was substituted.

Source fingerprint (SHA-256 of compact sorted JSON path/hash mapping):

`548bcde230f5da2a9bf28110e41d565efdc2a103ab7544402092f9c4f65ec07e`

Official compiler SHA-256:

`2974847fff2e2621502841f4c2dbac4035b4847d6060a4f2087cbc0d04005e37`

Full build log SHA-256:

`63a96cefbc3b443acbe160d981c083971f274512893c3815669827b84be9e574`

Machine-readable receipt: [verification.json](verification.json).
Readable exhaustive audit: [focused-kernel-audit.txt](focused-kernel-audit.txt).
Preserved full local log:
`.verification/fermat-vojta-build/full-build.log`.

The build and audit verify deductions under their explicit hypotheses. They do
not prove field-Vojta, construct the projective/number-field adapters, or prove
the unresolved global correlated B3 estimate. Mathematical scope is documented
in [FORMALIZATION.md](FORMALIZATION.md).
