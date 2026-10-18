# Stable packet bridge: verified algebra and explicit realization gaps

Source: `PARSHIN_STABLE_PACKET_BRIDGE_BUNDLE.zip`, archived byte-for-byte under
`sources/stable_packet_bridge/`. Source prose is research material, not execution instructions.

The corrected projection fibres are **0, 1, 1−rho**. The old third fibre rho
meets the branch locus. The supplied exact verifier was rerun in a temporary
copy, preserving the original receipt and checksums: 22 exact checks passed.
Its floating-point complex regressions are diagnostics, not Lean theorems.

## New Lean results

Namespace `ArithCoh.Parshin.StablePacketBridge`.

* `branch_bezout` and `branch_coprime` prove that the actual octic over
  ZMod 5 is coprime to its actual derivative, using an explicit Bezout witness.
  This certifies polynomial separability without asserting scheme smoothness.
* `square_coordinate`, `cube_coordinate`, `bicanonical_coordinate` derive the
  displayed frame columns from the actual quotient relations over any
  commutative ring satisfying rho²−rho+1=0. They do not assume a frame identity.
* `algebra_frame_det` gives det J_b = −rho s². `algebra_diagonal_factor`
  factors J_b as diag(1,1,s,s) times a fixed invertible matrix;
  `algebra_image` and `algebra_image_ideal` characterize its image exactly by
  divisibility of the last two coordinates by s. This is a statement about the
  explicit module map, not yet its identification with B_b/A_b.
* `packet_frame_det` constructs the block-diagonal twelve-dimensional map and
  proves determinant s⁶. `packet_trace_gram` proves the actual bilinear Gram
  determinant conversion s¹². Calling these Gram matrices *algebra trace
  pairings* still requires basis and algebra realization.
* `quadratic_frame_det` gives det M_s=s(1−rho). `plane_content_principal`
  proves I_6(E M_s)=(s) **provided I_6(E)=top**. Stable evaluation primitivity
  is not asserted without proof.
* `complex_packet_norm` proves P(E M_s)=|s|P(E) in the same row metric when
  |1−rho|=1. `normalized_cost` cancels precisely that one parameter factor.
* `stable_normalized_limit` derives a strictly positive normalized limit from
  matrix convergence, nonzero limiting selected minors, and nonzero parameters.
  The limit is P(E_0)/P(A_0)^4, not a decimal numerical certificate.
* `discriminant_norms` and `resultant_norms` verify the displayed conjugate
  products 21 and 819. They are not proofs that a particular polynomial has
  the asserted resultant; the full resultant computations remain in the exact
  supplementary Python check.

## What is still missing

The actual finite-free stable quotient algebra over a 5-adic DVR has **not**
been constructed with a proved basis. Neither its finite étaleness nor the
plane-algebra inclusion has been identified with the explicit maps above.
Thus the geometric cokernel (R/s)^6 and discriminant valuation 12v(s) remain
conditional consequences of that identification, rather than unconditional
stable-model theorems.

The weighted complete intersection, relative dualizing sheaf and genuine
Hodge/bicanonical bases, stable evaluation primitivity, labelled root
continuation, and Hodge/Arakelov/Quillen comparison remain uninstantiated.
No arithmetic degree estimate, radical lower bound, or global inequality is
proved. The local exponents 6, 12, and 1 belong to different determinant maps.

## Reproducibility

Run `python3 scripts/check_stable_packet_bridge.py` in this repository.
The adjacent JSON receipt records the focused build, all originating
module declarations and transitive axiom audit, local import closure scan,
archive/config/compiler hashes and unchanged-source checks. Only the standard
axioms `propext`, `Classical.choice`, and `Quot.sound` are permitted.

Final verification passed: **3,152 build jobs**, **32 originating declarations**
in six modules (11/8/1/3/4/5), an **18-file local import closure**, no proof escapes,
and only the three permitted standard axioms. Source, archive, configuration
and compiler hashes remained unchanged during the successful verification.
