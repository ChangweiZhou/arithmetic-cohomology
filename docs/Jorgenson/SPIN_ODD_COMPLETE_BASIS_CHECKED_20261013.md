# Complete original geometric odd Fourier basis

`originalSpinPhysicalOddHilbertBasis` is now a complete Hilbert basis of the actual physical-cover deck-anti-invariant L² subspace for each x, y and diagonal cover, every real a and positive b. Its vectors are exactly the previously defined signed parity/shear modes. No completeness hypothesis or replacement spectral carrier is introduced.

The proof uses the independently constructed full physical Fourier Hilbert basis and the literal geometric deck unitary. Even coefficients of an odd vector vanish by unitarity; the signed parity bijection covers all remaining frequencies. Orthogonality to the odd family therefore forces every coefficient, and then the original vector, to vanish.

The narrow original-family producer/audit4 and the new completeness producer/audit5 passed on 2026-10-13. All nine ordinary reports use only standard Lean axioms. The completeness retry only supplied the explicit complex scalar parameter to the existing bottom-membership lemma.

Atomic compatibility extraction: four existing odd-family declarations retain their exact names and bodies in `ForwardSpinPhysicalOddFourierBasis`. `ForwardSpinPhysicalOddGeometricModeCore` publicly imports the core, retains all original imports, and removes only those moved declarations. This wide geometric-mode facade remains UNCOMPILED; its C² and differential claims were not checked in this package.

Next geometric gates are exact physical Euclidean cell-area normalization, identification of the graph transport with literal homothety pullback, and the original scalar/odd closed-operator comparison. Intrinsic spin-line and (0,1)-form metrics, smooth/Sobolev domain identification, and canonical Quillen frame remain open. No full-branch build is claimed.
