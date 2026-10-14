# Original Haar reduced jump inverse

`WentworthCircleReducedTwoAbsDInverse` constructs the literal Fourier multiplier `1/(2|n|)`, extended by zero at frequency zero, on the original complex probability-Haar circle. It reuses the original complete two-sided Fourier transform and maximal `absDDomain`.

The checked endpoints give its exact coefficients and signed-mode action, zero constant coefficient, operator norm at most 1/2, membership in the original maximal domain, and both left and right inverse laws for `2|D|` on mean-zero inputs. No torus carrier or freely supplied inverse is used.

The unchanged historical `WentworthCircleAbsD` source was restored separately from its October 11 source-bound acceptance. The new inverse producer and ordinary seven-declaration audit passed on October 14 under Lean 4.28.0, pinned Mathlib 8f9d9cff, 180 seconds/source, 6500 MiB and one thread. All seven reports contain only propext, Classical.choice and Quot.sound. The preserved candidate header is superseded by this exact successful check. No full-branch build is claimed.

## Physical receiving edge

The intended relative correction is `R.comp(twoCapSewnQ sigma plus minus t)`, with this exact `R=(2|D|)⁻¹`. The original eight rank-one terms retain their actual source vectors, while each range vector is mapped by R. Mathlib’s existing rank-one composition identity and the 1/2 norm bound connect to the original shrinking nuclear mass budget.

The original geometric two-cap RQ receiver is still source-only and awaits qualification of its geometric prerequisites. Identifying the global metric outward normals and the physical primed jump-zeta determinant, with its constant mode, radius and seam length, remains necessary before concluding `det′N/length → 1/2` and the bosonization coefficient. This result does not identify a determinant of `I+Q` with that ratio.
