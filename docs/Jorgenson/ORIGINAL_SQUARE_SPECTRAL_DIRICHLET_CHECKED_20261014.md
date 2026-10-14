# Original square spectral Dirichlet identification

The existing `squareRegularizedZeta_hasSum` and `squareRegularizedZeta_dirichlet` now pass on the genuine complex half-plane Re(s)>1, for the original `PositiveIndex squareEigenvalue`. The eigenvalues remain `4π²(m²+n²)`, with exactly one zero mode removed. The actual positive heat is `squareThetaComplex(4πt)-1`. No new spectral continuation is defined.

Seven existing heat/zero declarations move with exact statements and bodies. Three actual square inputs derive Gaussian heat summability, the zero-removed heat HasSum, and inverse-power summability from the already checked original Epstein lattice. The original Dirichlet consumer keeps its signature; its HasSum proof directly reuses Mathlib `hasSum_mellin` and those checked inputs. This avoids restoring the unused general-torus spectral-control chain.

Original definitions passed as session66827. The actual-input producer needed only explicit ambient-function and target arguments for the subtype HasSum lemma; the repaired producer, original Dirichlet consumer and ordinary thirteen-report audit passed as69316, final2026-10-14 08:00:30 UTC. All reports use only standard axioms. The six compatibility facades retain their original public imports and are **uncompiled**.

Next receiver: `squareRegularizedZeta_eq_originalEpstein`, then `squareRegularizedZeta_eq_originalKroneckerRows`, on real s>1 with exact `(4π²)^(-s)` normalization. Actual first-Kronecker finite-part and derivative consumers remain to be validated before claiming the eta determinant. Intrinsic Dolbeault/Quillen normalization is a separate geometric boundary.

Protected local package; no external publication attempted. Detailed movement, source/artifact and terminal evidence remains local.
