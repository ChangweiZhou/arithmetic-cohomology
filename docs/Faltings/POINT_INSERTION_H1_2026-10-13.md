# Original complex-point insertion H1 (2026-10-13)

The actual complex-rational point is now proved a closed immersion from its
section equation and properness of the original complex-fibre map. Reusing
Mumford's checked `SupportedQuotientH1`, the literal original point insertion
cokernel has H1=0. The same result is attached to the last quotient of the
original two-point insertion filtration, including coincident points.

The coefficient remains the actual pullback of the supplied original locally
rank-one sheaf. Local frames are derived under pullback; no localization or
acyclicity premise is added. The standard `HasExt` instances on the curve and
Spec C and `EnoughInjectives` on Spec C remain explicit.

Four focused Lean 4.28 checks passed under the existing 180-second / 6500-MiB
limits: the body-identical AlgebraicFibres import narrowing, its original
point-filtration consumer, the new H1 producer, and its ordinary audit. All
three audit reports use only `propext`, `Classical.choice`, and `Quot.sound`.
Three qualified existing artifact families were reused, with no prerequisite
rebuild. The supported-H1 cores are the checked Mumford sources published at
`dce2d193a24e6f5494c10b51b7036d21b9af5edb` and its predecessors.

The eight compatibility facades are integrated atomically with their extracted
cores to avoid duplicate declarations. Their existing Faltings imports are
preserved, including previously narrowed imports; no umbrella Mathlib import
is reintroduced. Those broad facades were not compiled in this gate. The
narrow checked core includes the already checked localization proof repair.
No full-branch or other-descendant acceptance is claimed.

Still separate: identify the total iterated-insertion cokernel with the
geometric product-ideal double-point quotient; attach vanishing/cohomology to
the first and total quotient; prove the graded determinant/insertion-order
identity and the required metric/theta comparison. Incoming universal-family
sources are preserved and are not newly validated by this check.
