# Actual total-supported H0 determinant data

2026-10-14 20:17 UTC. Focused checked scope only.

The existing integralDeterminantData constructor has been extracted unchanged from ArithmeticSerreDeterminant into IntegralDeterminantDataConstructorCore, importing the already checked IntegralDeterminantAlgebraCore. It chooses generic-fibre coordinates using the existing canBasis/ofBasis recipe; it supplies no canonical comparison between independent coordinate choices.

OriginalTotalSupportedH0DeterminantCore retains the original originalDoubleSupportedH0DetData declaration body. Its carrier is literally HR(baseHom C.f, originalDoubleSupportedQuotient C E F N, 0), and its finite instance is the newly checked actual original total-H0 theorem. The actual integral determinant lattice is constructed, rather than supplied as an additional assumption.

Actual session73446: constructor and geometric consumer exit0, ordinary audit2 exit0; both reports use only propext, Classical.choice, Quot.sound. Source-bound terminals and log/stderr hashes were independently verified. Capture b9bb4f5c1da658c9321cbab092cefb69194098175d22975427398b79fd50c7c0.

Remaining: actual row determinant transport and section independence, opposite supported sheaf/H0 row on the same total quotient, original divisor endpoint normalization, same-lattice common-Cech/S6 pullback, graded Koszul comparison and insertion/model coherence. No complete DRR or branch-wide build is claimed.
