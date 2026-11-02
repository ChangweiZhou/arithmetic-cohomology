# Faltings focused build-repair checkpoint, 2026-10-12

This checkpoint repairs the first 18 failing Faltings calculation modules by
reusing their exact newer published main sources. Each is checked through the
pinned Lean 4.28.0 / Mathlib toolchain. The unused starter module contained no
mathematics; its umbrella import and unused options were removed.

- 19 focused source checks passed.
- A declaration-free recursive audit reports 63 endpoints using only the
  standard axioms `propext`, `Classical.choice`, and `Quot.sound`, or a subset.
- Exact source/artifact hashes, times, and complete logs are retained.
- No uncompiled point-fibre source or unverified missing dependency is included.

## Acceptance boundary

This is a checked cleanup milestone, not a completed proof of arithmetic
Riemann–Roch, Noether, or Faltings's arithmetic-divisor zeta theorems. Explicit
hypotheses of the calculation lemmas are unchanged. Conditional fixed-residue-
degree statements remain conditional.

The full branch build remains pending. Its second attempt stopped at the
unchanged protected `RequestProject/Parshin/PrymPair/Labels.lean` because of an
address-space allocation failure. Successful artifacts are preserved; the
protected source is being diagnosed separately without changing it.

The Faltings critical path remains the original geometric point-fibre Green
metric and determinant insertion isometry, followed by arithmetic Riemann–Roch.
