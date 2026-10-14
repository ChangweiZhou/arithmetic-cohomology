# Original Haar finite-presentation independence

`haar_finite_pairing_det_eq_of_rankOne_sum_eq` now proves that equal actual finite rank-one operators on the original complex probability-Haar circle have equal literal identity-plus-pairing determinants, even with different finite index sets.

The proof restricts both operators to the finite-dimensional span of their original range vectors and reuses Mathlib’s rectangular determinant identity. The full Haar Hilbert space is not assumed finite-dimensional.

The producer and ordinary one-declaration axiom audit passed on 2026-10-14 under Lean 4.28.0 and pinned Mathlib 8f9d9cff, with 180-second/6500-MiB/one-thread limits. The audit reports only propext, Classical.choice and Quot.sound. The preserved candidate header is superseded by this exact successful check. No whole-branch build is claimed.

## Original physical consumer

This closes the bounded finite representation-change step after the checked finite-section limit. The next target is the original mean-zero relative correction `(2|D|)⁻¹ Q`, where Q is the actual two-cap eight-rank-one correction. Merely taking a determinant of `I+Q` would not establish the physical jump ratio. The original reduced inverse, concrete shrinking-mass attachment, global metric/outward-normal identification and primed jump-zeta comparison remain separate. The final consumer is `logQ_prop51_from_forward_jump_ratio`, requiring `det′ N / length → 1/2`.
