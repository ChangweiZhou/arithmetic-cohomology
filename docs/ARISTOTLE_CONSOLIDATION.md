# Canonical consolidation of Aristotle archive (8)

Status: source integration checkpoint. The added integration modules are not yet compiler-verified in this tree. The existing PN theorem modules have 32 successful source/artifact-matched checks; their final axiom audit was interrupted by executor shutdown and has resumed. This document does not claim the semantic merge is complete.

Input: `358e1428-5d94-4cbc-acb8-d1514de27bae-aristotle (8).tar.gz`, SHA-256 `7780118ec5fe221f0dfc2fc9f9b432d4dac8f6d335649002cf78d261dfe7205d`. The original archive is retained unchanged. The separate alternative `RequestProject/PNTwist` implementation is not imported.

| Subject | Canonical implementation and integration |
|---|---|
| General projective space, total-degree grading, structure map, properness, finite standard cover, finite graded pieces | Existing `Round4E/ProjectiveSpaceCover` and `Round4E/ProjectiveCurve` retained |
| Actual `ArithCoh.Projective.PNTwist`, degree-n localization including negative degrees, coordinate frames | Existing `ProjectiveTwists` retained; no duplicate production definitions |
| Coordinate/pair/product sections, restriction naturality, frame independence | Existing `PNTwistSections`, `PNTwistIntersection`, `PNTwistFurtherRestriction` retained |
| P1 comparison, principal chart and overlap localization transport, six degree regressions, O(0) | Existing checked PN endpoints retained |
| Section multiplication, restriction/frame compatibility, local perfect pairing | `PNTwistMultiplication` adapted to the canonical existing sheaf and localization definitions; not a claimed sheaf tensor-product isomorphism |
| Proper/flat P1 structure map and dimension-one fibers | Aristotle `P1Structure`, `KrullDimCover`, `P1Fiber` added; `CanonicalGeometryComparison` checks alignment with canonical PN geometry |
| P1 arithmetic base action, H0/H1 finiteness and finite-projective model/duality benchmarks | Aristotle `P1BaseHom`, `P1Curve`, `Round4ETests` added; scope is the twist family O(n), not every invertible sheaf or every curve |
| Affine derived H1 vanishing | Aristotle `QcohAffineVanishing`, `TildeVanishing`: localization-of-sections criterion; all modules for Mathlib tilde on Spec; no all-q theorem |
| Projective-to-proper curve adapter | `ProjectiveCurveAdapter` derives properness from the existing closed embedding and PN properness; it adds no properness or cohomology-finiteness assumption |

The P1 grading, scheme, coordinate opens, constants map, and structure morphism are compared explicitly. No alias is introduced for the unimported alternative PN implementation. The optional general homogeneous-basic-open section theorem is not claimed; the canonical theory covers coordinate opens and homogeneous products containing a coordinate.

## Verification plan

1. Finish the interrupted PN endpoint audit, reusing all matching successful theorem artifacts.
2. Check the small multiplication adapter and its dedicated standard-only axiom audit.
3. Restore missing artifacts in the scoped independent integration dependency DAG. Preserve valid historical checks of unchanged sources; this step rebuilds missing import artifacts.
4. Compile all new Aristotle modules and the canonical geometry/curve adapters, then audit their actual endpoints. Use bounded parallelism only when resources permit.
5. Run forbidden-source scan, record exact source/runtime/import/artifact hashes and compiler logs, and preserve a project-artifact backup. Report only successful matching receipts as checked.

No general PN twist cohomology, Serre vanishing, general C7, or geometric dualizing-sheaf theorem is asserted. Queued work begins only after canonical consolidation: S3A closed-immersion pushforward/cohomology transport, then S3B finite partial twist presentations. Aristotle independently owns F2, all-degree projective-space twist cohomology.
