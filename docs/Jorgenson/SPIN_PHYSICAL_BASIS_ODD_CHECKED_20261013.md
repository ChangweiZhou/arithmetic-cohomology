# Actual physical Fourier basis and closed odd sector

The physical-cover Fourier Hilbert basis is now checked on the original complex quotient and its previously constructed normalized cell L² measure. Its vectors and coefficients are obtained by the actual geometric L² unitary. The literal deck translation is an involution with the derived Fourier parity signs; its odd and even subspaces are closed, and the explicit half-sum/half-difference projections give membership and exact reconstruction.

`ForwardSpinCoverPhysicalFourierBasis` and `ForwardSpinCoverPhysicalOddL2`, with their ordinary three- and eight-report audits, passed four bounded checks on 2026-10-13. All reports use only standard Lean axioms. The odd-sector import cut removes an unused scalar closed-spectrum dependency and adds the explicit module tactic import; a field-notation newline is repaired.

Atomic compatibility extraction: the three original full-basis declarations retain their exact public names and bodies in the new narrow core. `ForwardSpinCoverPhysicalClosedGraph` preserves every old import, publicly imports that core, and removes only those moved declarations. This wide compatibility facade is UNCOMPILED; its remaining graph claims have not been validated by these checks.

Next is completeness of the original parity-selected odd vector family and its actual maximal operator comparison. Intrinsic spin-line/form metrics, smooth/Sobolev domains and canonical Quillen identification remain open. No full-branch build is claimed.
