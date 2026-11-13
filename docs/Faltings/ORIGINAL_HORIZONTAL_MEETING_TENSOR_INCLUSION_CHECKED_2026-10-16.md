# Checked tensor identification and native inclusion for the actual full-fibre meeting

Date: 2026-10-16. Parent: 9d920c2a366d52ad225ce351e1f3dc9ec52584b4, existing codex/faltings-branch.

## Actual ideal, actual kernel and actual multiplication

For a number field K, the existing projective flat relative curve C, its relative effective Cartier divisor E, and any original base-scheme point v, let a : W = E_v → X_v be the actual horizontal meeting map into the full scheme-theoretic fibre. Its literal immersion ideal is I_W. If L is a genuine locally rank-one module sheaf on X_v, the checked theorem supplies
I_W ⊗ L ≅ twistDown a L,
where twistDown is the kernel of the actual pullback/pushforward adjunction unit. The isomorphism followed by the literal insertion-sequence inclusion equals the original sheafified ideal multiplication. On every pure section tensor i ⊗ s, this action is the included ideal section acting on s. The action and its pure-section formula do not require the local-rank-one premise.

The existing checked tensor comparison is reused; the private helper unfolds the canonical unit-kernel/immersion-ideal comparison and proves compatibility with the actual ideal inclusion. This is equality of the native module-sheaf morphisms, not merely equality of classes or an arbitrarily chosen line isomorphism. No global pure-tensor surjectivity, residue-flatness or reducedness hypothesis is introduced.

This closes the tensor/inclusion identification left open by the preceding full-fibre kernel line-property and weighted Euler milestone. The carrier remains the full fibre X_v and W = E_v; no identification with an individual vertical component is made.

## Exact focused validation

OriginalHorizontalMeetingTensorInclusionCore.lean has SHA256 7337761f0f4c038c52cc432d98cf04f4cfe8cce94df01c3600a51d1b7df768da. Its producer passed at 22:14:34 UTC and its ordinary four-declaration audit passed at 22:14:47 UTC on 2026-10-16. Both setup and compiler calls exited zero, with empty stderr. All four reports use only propext, Classical.choice and Quot.sound. Root independently accepted the exact evidence at 22:15:27 UTC. The source and audit did not change after their initial preparation.

The preserved first launch stopped at the driver's control-hash assertion because its gate path still referred to the previous gate. It ran no setup/compiler and staged no sources. The approved repair changed only the driver/control paths; the successful execution retained the same source bytes and allocation origin. The receipt also retains the earlier pre-admission control-cap correction. Neither event is hidden or represented as a failed proof.

## Minimal dependency integration and explicit compatibility status

The 39-source active closure contains 35 sources already byte-identical on the parent. The packet adds the checked OriginalKernelTensorMultiplicationCore, reuses the exact checked TwistTensorCore published on the original DRR branch at 8509f4418c1c4582b5e2f8158117aaa369c2d24d, and includes only the new receiver/audit plus the documentation below. No broad merge is performed.

F previously split five scalar/frame lemmas into TwistTensorFrameCore. The checked DRR owner places them in TwistTensorCore. The complete old TensorIso block, containing all 20 prior declarations, is byte-identical; the complete Smul/Frame blocks and all five relocated declarations are byte-identical too. No public declaration is removed. TwistTensorFrameCore becomes an explicitly UNCOMPILED import-only compatibility facade re-exporting the checked owner, avoiding duplicate ownership while preserving the old import path. That facade was neither installed in the active workspace nor compiled in this checkpoint. The historical source-only/unaccepted header in the exact checked DRR source is superseded by its passed producer/audit receipts and this note; the checked source bytes are deliberately unchanged.

The exact axiom output and compact evidence are in verification/faltings-native-meeting-tensor-inclusion-20261016/. The compatibility distinction is part of the receipt; the receiver's successful audit does not claim a whole-branch build or validation of every aggregate facade.

## Remaining work

Positive-twist cancellation and its Euler transport are not proved here. The individual-component comparison, cycle/principal-divisor assembly, global arithmetic RR and its metric comparisons remain separate. No new global gluing theorem or complete RR result is claimed.
