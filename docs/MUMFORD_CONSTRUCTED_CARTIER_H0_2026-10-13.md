# Constructed original Cartier H0 presentation: checked milestone

For the original arithmetic curve C, its finite-flat Cartier divisor E, an actual module sheaf N and `LocallyRankOne N`, the new producer derives compactness from C's proper structure map, constructs finite affine common frames of N, and builds the actual chart isomorphism of N restricted to E. The native Cartier H0 coordinate map is then constructed and proved equal to the intrinsic section map. No chart isomorphism or cohomology comparison square is supplied.

`OriginalCartierLineH0Presentation` and its ordinary audit passed local Lean 4.28 checks on the first attempt. Four reports use only `propext`, `Classical.choice` and `Quot.sound`. This checked status supersedes the preserved source's earlier UNCOMPILED preparation comment. All 32 project predecessors in the narrow union were already accepted; no prerequisite rebuild was used. Detailed verification records stay local.

The exact endpoints are `originalLineAffineFrames`, `originalCartierLineChartIso`, `originalConstructedCartierH0Coordinates` and `originalConstructedCartierH0Coordinates_eq_intrinsic`.

Next: the genuine tensor-product chart and its original squared-line specialization, followed by fixed-reference determinant coordinates and H4 transport. Global norm descent, the canonical Mumford section and its orders/base-unit normalization, and full DRR remain open.
