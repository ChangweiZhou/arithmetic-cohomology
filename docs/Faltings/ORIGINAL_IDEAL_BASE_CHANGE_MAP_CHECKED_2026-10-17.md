# Checked canonical global ideal base-change map

Date: 2026-10-17. The producer and focused audit completed at 01:08 UTC;
their exact sources and evidence were independently accepted at 01:09 UTC.
This is a focused qualification, not a full branch build.

## Actual construction and normalization

Let k : W → D, m : W → Y, i : D → X and j : Y → X form a commutative
square, k ≫ i = m ≫ j. The ideals are the actual sheaf kernels of the
structure-sheaf maps, not abstract substitute modules.

OriginalIdealBaseChangeMapCore.lean constructs the canonical adjoint-side
map I_i → j_* I_m using preservation of kernels. The pullback/pushforward
adjunction then constructs j* I_i → I_m. No local choice, flatness,
reducedness, local-isomorphism or desired-global-isomorphism assumption
is used. The inclusion-normalization equation is proved for this actual
map: composing with I_m → O_Y equals pullback of I_i → O_X followed by
the canonical pullback-unit comparison. Because I_m → O_Y is a monomorphism,
that normalization uniquely determines the map.

The construction is specialized to the original horizontal meeting and
original full vertical fibre at an original base-scheme point. On an affine
open, the inverse of the already checked native kernel/tensor comparison
agrees on 1 ⊗ x with the canonical map's adjoint, expressed through the
actual ideal-sections isomorphisms. The full fibre has not been replaced
by a reduced fibre or an individual component.

## Precisely what remains open

The adjoint-side one-tensor equation has not yet been transported to the
restricted pullback sheaf. This packet does not prove global IsIso for the
canonical map and does not identify the common-frame positive meeting line
with pullback of a globally specified original-surface Cartier positive
twist. Those remain separate comparison steps. Individual-component/cycle
comparisons, actual-H0 unit-ball/determinant volume, canonical metric/measure,
and full arithmetic Riemann–Roch are also unchanged and open.

In particular, a canonical inclusion-normalized map and uniqueness are not
being reported as an isomorphism theorem. No existing gap is marked complete
beyond the construction, normalization, uniqueness and adjoint compatibility
explicitly stated here.

## Exact focused checks and preserved failures

The final producer and four-declaration audit each passed their own-header
setup and compiler calls: all four calls exited zero, and both compiler
stderr streams were empty. The four exact theorem names in the attached
audit log report only propext, Classical.choice and Quot.sound.
Setup replayed existing dependency linter warnings about an unused simp
argument and unused section variables; the new producer emitted no warning.

Four prior producer attempts failed. Their terminal, log, source and setup
hashes and the preserved source/setup archive hashes are retained in the
compact receipt. Repairs corrected a category-identity name, made kernel
and composition reductions explicit, retained the intended commutative-square
parameters, used an explicit private-helper reference, and proved the remaining
transport equality using the presheaf functor identity law. The final repair
qualified the section-component API. No new geometric assumptions, imports,
heartbeat increase or weakened normalization conclusion was introduced.
Only the final accepted source is included; failed candidates, large raw logs
and compiled artifacts are excluded. Artifact hashes remain in the receipt
as provenance, not as distributed compiled files.

All 39 transitive project dependency sources match their Git blobs on the
recorded parent commit. No dependency source or compatibility facade is added.
The protected [hostile-bisection memo](../FALTINGS_HOSTILE_BISECTION_GAPS_2026-10-16.md)
is unchanged; the [active gap ledger](../FALTINGS_ACTIVE_BISECTION_AND_GAP_LIST_2026-10-12.md)
receives only a dated prefix and preserves its prior bytes.

See the [compact checked receipt](../../verification/faltings-original-ideal-base-change-map-20261017/CHECKED_RECEIPT.json)
and [exact four-name audit output](../../verification/faltings-original-ideal-base-change-map-20261017/OriginalIdealBaseChangeMapAudit.log).
