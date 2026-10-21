# Isolated build status — 2026-10-20

Historical session report, retained for provenance. Its statements about unbuilt
packages and session scope are not a current combined-tree build inventory. See
ARISTOTLE_SUMMARY.md for the latest reconciled status.

Per the request, no full build was run. Only isolated builds of small, self-contained slices.

## Built (no errors, no warnings)
- `lake build Iut4Sec1`: the whole IUT IV §1 library (Mathlib only).
- `lake build <80 modules>`: every `Iut.*` module whose import closure uses only Mathlib, with no other external package. The list is in `scripts/AuditIsolatedSlice.lean`. It includes `Iut.Cor312.{Container,ContainerHull,HolomorphicHull,LogVolume,Procession,...}`, `Iut.Abc.Counting.*`, `Iut.Frobenioid.*`, `Iut.EtaleTheta.*` and `Iut.HodgeTheater.*`.

## Axiom audit
`lake env lean scripts/AuditIsolatedSlice.lean` gives: `checked 3372 declarations; nonstandard: 0`.
Every public declaration in these modules uses only `propext`, `Classical.choice` and `Quot.sound`.

## Text scan
The `Iut`, `Iut4Sec1` and `Comparator` sources contain no `sorry` and no `axiom` declarations. The one exception is the intended statement placeholder in `Comparator/Challenge.lean`.

## Not rebuilt in this session
These modules need the unbuilt external packages (pi1, tempered-fundamental-groups, tate-curves-theta, padic-log-volume, genl, heights, orbicurve-cores):
- `Iut.Concrete.ThetaRegion` (102 modules)
- `Iut.MainTheorem` and `Solution` (about 185 modules)

Building them would amount to the full build. Their status is the one recorded in `IUT_WORK_SNAPSHOT.md`.

## Mathematical status (unchanged)
- `Iut.Cor312VariantHolds` (the Corollary 3.12 variant) is not proved. The project marks it explicitly as an out-of-scope specification boundary.
- ABC is proved only conditionally on it: `Iut.classicalABC_of_variant` and `Iut.abc_of_cor312Variant`.
