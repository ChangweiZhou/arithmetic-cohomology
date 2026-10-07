# Confirmed isolated-triple Prym results

Public entry: `RequestProject.Parshin.PrymTripleConfirmed`.
Namespace: `ArithCoh.Parshin.PrymTriple`.

This publication contains the twenty isolated-triple modules that have passed
an exact-source targeted Lake build. It publishes confirmed results from the
parallel development alongside `RequestProject.Parshin.PrymIndependent`.

## Certified content

- `Weights`, `SourceFrames`, and `Stable` construct the source exponents,
  symmetric-square scaling factors, and the integral 6-by-189 packet. They
  prove the actual coordinate identity
  `diag(r²,1,1,1,1,1) * stable = raw * diag(r^w)`.
- `Regime` uses primitive branch-unit conditions to prove separation and the
  raw discriminant order `12 v(r)`. It proves an attained weighted minimum
  over the complete maximal-minor system, retaining the target cost `2 v(r)`.
- `Charts`, `ModelAlgebra`, and `Canonical` prove substitution identities,
  component gluing and section-coordinate equivalences. `Target` constructs
  the diagonal target-lattice quotient `R/(r²)` and its length `2 v(r)`.
- `PolynomialColumns`, `GoodPairs`, and `SupportOrders` identify actual
  selected polynomial columns and their branch-support costs. `Grade` proves
  its specified coefficient identity. No census exhaustiveness is inferred
  from these results.
- `Examples`, `Pivots`, and `BlockCokernel` prove the specified raw/stable
  determinant changes and construct the individual cyclic cokernels
  `R/(r²)` and `R/(r)` under their explicit hypotheses.
- `EvenOdd`, `Fixed`, `Repair`, and `Ideals` prove the fixed four-block
  packet's actual cokernel `R/(r)`, its non-surjectivity for a nonunit `r`,
  and surjectivity after the stated additional block. The entire fifteen-column
  repaired packet has unit maximal-minor ideal. `Raw` supplies the raw
  surjectivity result under its stated branch conditions.

## Scope

The matrices, quotient maps, and coordinate identities are constructed in
Lean. Applying them to actual Prym Hodge lattices still uses external
geometric normalization, cohomology/base-change, and integral comparison
inputs. This is not an end-to-end formalization of stable curve geometry.

The continuing development's `Labels`, `Orders`, `Results`, and full `Audit`
modules are excluded from this publication: their final validation was not
complete at the publication cutoff. In particular, this publication does not
claim the complete 560-pair census or the final theorem for every triple
placement. Nested/multiple clusters, characteristic two, nonhyperelliptic
stable boundaries, geometric archimedean metrics, and global height/BMY
inequalities remain outside its proved scope.

## Verification

The public entry has passed `lake build RequestProject.Parshin.PrymTripleConfirmed`.
The twenty modules contain 130 theorems, 81 definitions, three abbreviations,
and one structure. `PrymTripleConfirmedAudit.lean` requests fresh axiom receipts
for all 215 public declarations; allowed dependencies are only `propext`,
`Classical.choice`, and `Quot.sound`. Results and exact source hashes are in
`prym-triple-confirmed-validation.json`; receipts are retained in
`prym-triple-confirmed-axioms.log`.

Reproduce from the repository root:

```sh
lake build RequestProject.Parshin.PrymTripleConfirmed
lake env lean RequestProject/Parshin/PrymTripleConfirmedAudit.lean > docs/Parshin/prym-triple-confirmed-axioms.log
python3 scripts/check_axioms.py RequestProject/Parshin/PrymTripleConfirmedAudit.lean docs/Parshin/prym-triple-confirmed-axioms.log
```
