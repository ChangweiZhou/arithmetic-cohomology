# Checked all-positive-scale fractional-row residual bound

For every r > 0, p > 1/2 and theta in [0,1], the actual fractional shifted row differs from twice the integral of actualRealRowKernel over (0,infinity) by at most 2*(1/r^2)^p. The row is defined by the two actual nonnegative half-lattice sums. Both endpoint shifts are included. No supplied convergence or eta premise is used.

The literal original definition and sandwich theorem are unchanged. The residual proof reuses the already checked monotone integral comparison helpers under unique private identifiers. Disclosed local API repairs expose casts and local aliases and explicitly instantiate zero_pow at nonzero exponent 2. All original public statements and hypotheses are preserved.

Session 37360 checked the sandwich producer, then stopped at the residual proof's final zero-power simplification; that failure remains preserved. Session 27494 checked only the repaired residual producer and ordinary audit2, terminal exit 0 at 2026-10-14 21:32:52 UTC. The passed sandwich was retained without rebuilding. Both exact audit reports contain only propext, Classical.choice and Quot.sound. Acceptance reconciliation rehashed 8 families / 112 artifacts and all source-bound terminal evidence.

Capture SHA256: 1e492eae2c766920ca6690829fa6667106c7c8b3de687586fdac56baa30b0dc6.

ForwardEllipticFractionalShiftBound.lean and ForwardEllipticAllScaleRows.lean remain explicitly UNCOMPILED compatibility facades. Only the moved declarations are removed and checked core imports added; every prior import and unmoved byte is preserved. Their other proof candidates are not certified by this result.

This closes the fractional-row uniform residual estimate prerequisite of existing gap 2. Attachment to the original arbitrary-shift integer row, outer-row convergence, full-lattice convergence, unconditional row equality, general eta finite part and original raw determinant remain open. Raw spectrum 4*pi^2/b^2 and actual analytic b^s scaling remain unchanged. No physical area-one operator or whole-branch validation is claimed.

The preserved donor phrase “First missing ALL-r spectral bound” describes its historical role; this bound is now checked by the exact receipt above, while the integer-row, outer-convergence and eta gaps remain open.
