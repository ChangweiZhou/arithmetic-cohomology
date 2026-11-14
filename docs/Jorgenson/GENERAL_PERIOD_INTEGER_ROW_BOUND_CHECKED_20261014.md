# Checked arbitrary-shift original integer-row residual bound

For every r > 0, p > 1/2 and arbitrary real u, the actual original integer-frequency shifted row differs from twice the integral of actualRealRowKernel over (0,infinity) by at most 2*(1/r^2)^p. No supplied convergence or eta premise is used.

The core first proves integer-periodicity by an actual additive equivalence of Z, then splits the row at the fractional part of u into the two genuine half-lattice sums. Accepted all-positive-scale summability justifies the split. The negative half uses simultaneous reflection of its argument, and floor/fract reindexing attaches the arbitrary real shift to the checked fractional-row residual estimate.

All three original public statements and docs are preserved. The integer-periodicity and bound proof bodies are byte-exact. The sole proof repair removes erroneous .symm from the negative-half conversion, using the checked equality in its actual direction; no hypotheses are added.

Session 15219 checked the producer and ordinary audit3 on the first attempt, exactly two compiler calls, terminal exit 0 at 2026-10-14 21:43:28 UTC. All three exact audit reports contain only propext, Classical.choice and Quot.sound. Acceptance reconciliation rehashed 10 families / 140 artifacts and all source-bound terminal evidence.

Capture SHA256: 5ae29e51db58908dd781b410cac430d9f894d2dda97a10a5d036818506a8af6f.

ForwardEllipticOriginalIntegerShift.lean and ForwardEllipticAllScaleRows.lean remain explicitly UNCOMPILED compatibility facades. Only the moved declarations are removed and the checked core import added; every prior import and unmoved byte is preserved. Their other proof candidates are not certified by this result.

This closes the original arbitrary-shift integer-row attachment and residual-bound prerequisite of existing gap 2. Outer-row convergence, full-lattice convergence, unconditional row equality, general eta finite part and original raw determinant remain open. Raw spectrum 4*pi^2/b^2 and actual analytic b^s scaling remain unchanged. No physical area-one operator or whole-branch validation is claimed.
