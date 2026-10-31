# Checked original determinant-data pullback

The complete original `IntegralDeterminantData.pullback`, `pullback_lattice` and `pullback_rank` declarations now live in the narrow `DeterminantDataPullbackCore`. Their bodies and public names are unchanged. The core imports the checked determinant algebra directly; the compatibility facade retains its original public `ExactRow` import.

The core producer and ordinary three-report audit passed on 2026-10-13 at 20:22 UTC with Lean 4.28.0 and pinned Mathlib. The reports use only standard axioms. The actual generic basis is transported through the same integral equivalence, while the integral lattice remains literally the original lattice. No basis equality or arbitrary scalar is assumed.

The broader `DeterminantDataPullback` facade remains uncompiled in this focused check. The original two-order supported-row comparison and graded quotient exchange remain downstream.
