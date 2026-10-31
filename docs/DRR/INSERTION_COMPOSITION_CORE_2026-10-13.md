# Original insertion composition and model transport

`InsertionCompositionCore` isolates the original two-stage tensor insertion,
its pure-tensor equation and associativity, and cancellation of the actual
intermediate model comparison. All four declaration bodies and statements
are unchanged from the existing source; there is only one explicit Mathlib
import and no project prerequisite.

The core producer and its own ordinary-import recursive audit passed under
the unchanged 180-second / 6500-MiB per-source bounds. All three reports list
only `propext` and `Quot.sound`. The two compatibility consumers retain all
of their old imports and reexport the moved declarations atomically; their
broad bodies remain uncompiled. Detailed evidence stays local.

This is the algebra used by `originalTwoStageFiniteInsertion_eq_published`:
a real intermediate line-model change cancels inside the full tensor map,
leaving the genuine final comparison. It is reusable over any commutative
ring. The original arithmetic instantiation, two-order filtered determinant
diagram and remaining quotient-factor Koszul sign are outside this check.
