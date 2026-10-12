# Actual compact real-plane tests in the original complex chart

The original test-function carrier now contains the literal compactly supported
smooth real plane function pulled back through the complex-to-real-plane
linear equivalence. Its arbitrary real directional derivative is proved,
including exact x and y derivative formulas for directions 1 and i.

Both the producer and its ordinary-import recursive axiom audit passed under
the official Lean 4.28 runtime, 6500 MiB and 180 seconds per source. Three reports
use only propext, Classical.choice and Quot.sound. All seven unchanged project
inputs and three configuration files match published Git blobs.

This is a genuine test-function attachment needed to apply the original weak
chart derivative identities to real cutoff tests. It does not yet transport
the weak derivatives into logarithmic coordinates, prove boundary regularity,
or close the exterior Dirichlet-to-Neumann graph-core theorem.
