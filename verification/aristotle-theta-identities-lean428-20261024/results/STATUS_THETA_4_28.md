# Theta automorphy / periodic quotients — Lean 4.28 scratch check

Toolchain: Lean v4.28.0, Mathlib commit 8f9d9cff6bd728b17a24e163c9402775d9e6a365.
Namespace: `IutBridge428.ThetaAutomorphy`. Full project build: success, no errors, no warnings.
No `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by` or `opaque` in either file.

| File | SHA-256 |
| --- | --- |
| `ThetaAutomorphy.lean` | 71e22aff683e35930b30b2c07b1e50de6286a73d3999b1092b37c2ccb6ca4908 |
| `ThetaPeriodicQuotient.lean` | f98facb0da3a4e472c45ffaab58e75d8559c39af07c933a3d7d4eab70d857294 |
| `AxiomCheckTheta.lean` | 23be240a060f2f7fbb1490130257cd4a48ddadf0b7d9c944ed9cea464e70dfb0 |

Imports:
- `ThetaAutomorphy.lean`: `Mathlib.Analysis.Normed.Field.Basic`, `Mathlib.Analysis.Normed.Ring.Lemmas`,
  `Mathlib.Tactic.LinearCombination`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Topology.Algebra.InfiniteSum.Ring`.
- `ThetaPeriodicQuotient.lean`: `RequestProject.IutBridge428.ThetaAutomorphy`,
  `RequestProject.IutBridge428.NormalizationQuotient` (the previous file, unchanged).

Axioms (all 17 audited statements): `[propext, Classical.choice, Quot.sound]`.
Audited: two_mul_e, e_add, theta_shift, doubled_shift, doubled_neg, doubled_shift_zero/one/two/neg_one,
F_periodic, lam_periodic, F_eq_F_mul_lam_pow, lam_cocycle, root_coordinate_series,
F_eq_F_mul_lam_pow_via_units, lam_cocycle_via_units, root_coordinate_series_via_units.

Notes:
- No summability hypothesis: `Equiv.tsum_eq` and `tsum_mul_left` (division ring) hold unconditionally;
  the results are identities of the `tsum`-defined scalars (both sides 0 if the series diverges).
- Periodicity of `F`, `lam` needs no nonvanishing hypothesis because `x / 0 = 0`; this does not prove
  regularity, unit property, or algebraicity.
- Multiplicative identities need only `doubled (p ^ (N * k)) u ≠ 0`; the `_via_units` versions
  (instantiating the generic lemmas at `G := Kˣ`) need every theta value occurring to be nonzero.
- Integration under 4.32 as non-module files: remove `module`, change `public import` to `import`,
  delete `@[expose] public section`.
