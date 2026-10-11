# DRR CP2: thick-node cotangent determinant and canonical finite orders

Branch: codex/drr-branch. Status: uncompiled Lean source candidate, not a verified proof of global Mumford/Deligne.

## Actual geometric local module

For R=O_K and nonzero-divisor t, the original Mumford.NodeCotangentDefect.nodeCanonicalMap for A=R[x,y]/(xy-t^e) has cokernel R/(t^e), by the existing proved nodeDefectEquiv and nodeResidueEquiv. The original pow_mul_cancel_of_nzd supplies regularity of t^e. The new thickNodeCokernelEquiv constructs this R-module equivalence including e=0.

The new thickNodeCokernelDetClass constructs the finite-module instance by the original equivalence and applies the existing DRR.ModuleDet.modDet, with a genuine quotient projective presentation. The original TorsionIntegralDeterminantLine also preserves the actual inverse-ideal determinant lattice and its canonical rational section 1, rather than just a Picard class.

The source gives at all finite primes v simultaneously:

    ord_v(1; det coker(nodeCanonicalMap on xy=t^e))
      = ord_v((t^e)) = e * ord_v((t)).

The finite arithmetic degree follows from the actual inverse-ideal lattice norm and the existing torsion_det_calibration:

    deg_fin(det R/(t^e)) = log #(R/(t^e)) = e * log #(R/(t)).

It applies to composite t with support at many primes; for e=0 both cokernel and correction are trivial. The finite-only zero log metric at infinite places is bookkeeping, NOT the Quillen/Faltings/Deligne metric.

## Verification

The local environment has no Lean/lake executable or Mathlib cache; no typecheck or axiom audit was executed. Pinned Mathlib revision 8f9d9cff6bd728b17a24e163c9402775d9e6a365 was inspected for the exact API: Ideal.span_singleton_pow, FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow, Module.Finite.of_surjective. The inherited torsion determinant candidates remain uncompiled.

A separate local Python test passed 25,000 exact-integer cases including e=0, repeated prime factors, and ±1 unit changes. It checks algebra, not Lean or global sheaf geometry.

Focused verification commands when a Lean checkout is available:
    lake build RequestProject.DRR.Noether.ThickNodeCotangentDeterminant
    lake env lean RequestProject/DRR/Noether/ThickNodeCotangentDeterminantAudit.lean
    python3 tests/drr_thick_node_cotangent_regression.py

## Explicit remaining gaps

CP1: the canonical generic Mumford section from the original determinant and norm-defined Deligne pairing, with Koszul signs and naturality. CP2 global: identify the actual surface's full cotangent defect complex with these local node modules, including residue extensions, support and gluing; compute orders for the SAME canonical Mumford section. CP3–5: the integral canonical Mumford and arbitrary-line DRR comparison. CP6: true GAGA/Quillen metric, Bott–Chern anomaly, Faltings/Deligne/Wentworth constants and 2π normalization. These are NOT proved here.
