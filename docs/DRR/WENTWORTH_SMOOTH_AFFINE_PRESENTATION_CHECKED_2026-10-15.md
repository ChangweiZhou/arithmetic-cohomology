# Checked smooth affine presentations of actual section algebras

The exact existing SmoothAffinePresentation and SmoothAffinePointPresentation sources passed bounded Lean 4.28.0 checks on 2026-10-15, with Mathlib pinned to 8f9d9cff6bd728b17a24e163c9402775d9e6a365. A three-declaration audit uses only propext, Classical.choice and Quot.sound. The sources are unchanged from branch parent 917da1214867be347a43fb47f84cbadc8fd8e966.

## Checked statements

- Under explicit SmoothOfRelativeDimension n f, every point has a selected affine neighborhood whose actual section scalar algebra is standard smooth of relative dimension n. The scalar map includes the actual structure morphism and ΓSpecIso transport.
- A genuine over-base complex rational point factors through any open containing its image, preserving composition with the open immersion and the over-base identity.
- Such a point lies in a selected affine neighborhood with a finite submersive presentation of that actual section algebra, with P.dimension = n.

## Exact validation

Two producer compiler calls and one audit compiler call succeeded. Each source used its own no-build setup, rehashed pinned imports, the one-target compiler guard, and caps of 180 seconds, 6500 MiB and one thread. The compact receipt records source hashes, exact terminal paths and hashes, output hashes, audit declarations and the captured session. No whole-branch build is certified.

- [Receipt](../../verification/wentworth-physical-smooth-presentation-20261015/receipt.json)
- [Audit output](../../verification/wentworth-physical-smooth-presentation-20261015/audit.log)
- [Audit source](../../RequestProject/Archimedean/WentworthPhysicalSmoothPresentationAudit.lean)

## Remaining boundary

These results select a suitable new smooth presentation. They make no Jacobian-rank claim about an arbitrary previously chosen finite presentation. Actual analytic coordinate charts, analytic openness and gluing, global rational-point topology, analytic compactness, line-bundle analytification, evaluated partitions, the prescribed Arakelov metric and the global operator domain remain separate obligations. The physical Green/RQ and determinant comparison are not concluded.
