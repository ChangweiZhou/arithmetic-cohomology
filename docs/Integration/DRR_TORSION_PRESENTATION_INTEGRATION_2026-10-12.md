# Original torsion-presentation coordinate integration — 2026-10-12

## Checked result

The actual tensor/dual determinant of the ideal presentation now has a
canonical linear coordinate in the number field. Its image is proved to be
the original inverse-ideal lattice, and the generic section `1` has the
original ideal's valuation relative to that image. No image-lattice or
section-order identity is assumed.

Endpoints in `ArithCoh.DRR.Noether`:
- `quotientPresentationCanonicalLatticeEquiv`
- `quotientPresentationCoordinate_apply`
- `quotientPresentationCoordinate_injective`
- `quotientPresentationCoordinate_range`
- `quotientPresentationCoordinate_sectionOrd`

## Atomic source cleanup

Three existing tensor/dual definitions move, with unchanged names and byte-identical
bodies, from `IntegralTwoTermDeterminantTransport` to `IntegralLambdaLine`.
The existing ideal-presentation, inverse-ideal and section-order declarations move,
also unchanged, from `TorsionIntegralDeterminantLine` to `TorsionPresentationLattice`.
Both original facades retain all former imports and all remaining declaration bytes;
each adds the new import and removes precisely its moved block. The four-file move
must stay together to avoid duplicate declarations. Original source snapshots and
exact old/new hashes are retained in the accompanying acceptance record.

## Exact validation boundary

Six bounded Lean 4.28 compiler calls passed: the two extracted modules,
the unchanged `GenericLine` prerequisite, the new coordinate attachment,
and two ordinary recursive axiom audits. The audits report thirteen declarations,
all depending only on `propext`, `Classical.choice`, and `Quot.sound`.
The already accepted `RootDescent` family was reused only after exact source,
setup, artifact, and original successful-receipt checks. All other source files
in the checked closure are included in the source bindings.

**The two broad facade files were not recompiled.** Their integration is supported
by exact source/import block-move checks, rather than a full affected-import-graph
build. The finite-degree facade still has its existing excluded dependency through
`Boundary`; no excluded source was read, copied, changed, or built. No full branch
or full DRR acceptance is claimed. The pre-check source bindings retain their
historical preparation status; the later successful compiler receipts record
acceptance of the narrow scope listed above.

## Remaining arithmetic work

The incoming finite-degree theorem already has source-bound successful evidence
on main; its local validation is gated by the import architecture. The present
attachment does not construct global torsion-sheaf gluing, the global Mumford
rational section, an infinite-place metric, or the Quillen/Deligne comparison.

Source base: `1daf1c6024ef2d7798601c6f4c74ba09e54fff33`.
Evidence: `verification/drr-torsion-presentation-20261012/ACCEPTANCE.json`.
