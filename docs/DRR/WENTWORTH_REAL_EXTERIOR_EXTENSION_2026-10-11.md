# Real exterior extension and exact disk area transport

Eight new Lean sources; nine standard-only recursive axiom reports. Focused checks use Lean 4.28.0, pinned Mathlib 8f9d9cff, one thread, 6500 MB, 180 seconds per source and default heartbeats. All inherited project inputs are byte-identical to the published Wentworth branch. No hosted CI or whole-repository build.

## Actual constructions

The explicit real-linear complex coordinate map sends the Cartesian round disk to the complex Euclidean closed disk. Complex Lebesgue measure and actual product Lebesgue measure give equal integrals, proved using the genuine measure-preserving equivalence. No isometry between the product and complex norms is claimed.

An original globally smooth real scalar has a constructed real compact plane extension near any compact coordinate subset. The actual Wirtinger dbar and Hessian-trace Laplacian are identified with those of this extension, including the Cartesian Laplacian.

Separately, an arbitrary real scalar datum smooth on an open neighborhood U of a closed region S has a constructed original globally smooth real extension agreeing on a neighborhood of S. A genuine smooth manifold cutoff equals one near S and zero near U's complement. No extension, gluing, or cutoff witness is supplied. The specialization takes S to be the actual closed exterior of an original coordinate disk, so equality includes the boundary circle. Values of the supplied total function outside U need not be smooth or real.

## Scope and next bridge

The exterior input is genuinely smooth on an open neighborhood of the closed exterior. This does not assert extension for arbitrary rough Sobolev data. The construction preserves the scalar germ, which supplies the subsequent differential and harmonicity attachment. The compact-cap Green subtraction and normal-flux identity are a separate locally checked chain with an explicit publication hold inherited from the original closed Green theorem. Those held sources are excluded here. No bounded exterior DtN operator, bosonization coefficient, or DRR completion is asserted.

Source context: Wentworth, Lemma 3.3, pages 343–344, https://www.math.umd.edu/~raw/papers/bose.pdf. Existing boundary conventions remain dtheta/(2pi), physical arclength exp(b) dtheta, and the exterior normal opposite to the disk outward normal.
