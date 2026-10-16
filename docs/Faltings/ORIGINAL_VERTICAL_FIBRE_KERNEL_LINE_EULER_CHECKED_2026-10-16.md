# Checked line property and weighted Euler identity for the actual full-fibre kernel

Date: 2026-10-16. Parent: 38780d1700dc4b68faa0efc0c3e40c1779e2ffc2, existing codex/faltings-branch.

## The same literal kernel is now a line sheaf

Let K be a number field, C the existing projective flat relative curve, E its relative finite-flat effective Cartier divisor, v an arithmetic height-one prime, and L a genuine locally rank-one sheaf on the full scheme-theoretic vertical fibre X_v. Let a : W = E_v → X_v be the actual horizontal meeting map. The checked theorem ArithCoh.Faltings.Calculus.originalVerticalFibre_horizontalInsertion_line_euler_eq_weightedIntersection proves both:

- LocallyRankOne (twistDown a L).
- χκ(v)(L) − χκ(v)(twistDown a L) equals the integer conversion of the complete nonreduced sum of original surface local intersection lengths times original surface residue-field degrees.

Here twistDown a L is the literal kernel of the original adjunction unit L → a_*a^*L used in the earlier Euler theorem. Its carrier, unit map, native scalar actions and Euler terms are unchanged. Each Euler number is dim H0 − dim H1, and both H1 terms remain. The earlier finite-coordinate-algebra theorem makes the weighted extended-natural sum finite, so its toNat conversion loses no multiplicity.

The new proof combines the checked local rank one of the actual meeting ideal with the existing accepted local-frame theorem for that same insertion kernel, then pairs the resulting line property with the already checked Euler identity. The line property is derived, rather than assumed.

## Exact accepted source dependencies

Three previously accepted D source owners are needed and absent from the parent:

- RequestProject/DRR/Divisor/TwistLocalFramesCore.lean
- RequestProject/DRR/Divisor/InsertionKernelLocalFramesCore.lean
- RequestProject/DRR/Divisor/InsertionKernelRestrictionCore.lean

They are published unchanged. Their source bytes and accepted receipts match the original D copies; all 42 donor artifact hashes and their successful compiler logs/stderr were rechecked. Their proof route transports canonical adjunction kernels under coefficient frames and open restriction, then uses the unit-kernel ideal comparison. It does not construct a tensor-product identification or cancellation theorem. TwistUnitIdealCore, also in the active closure, is already byte-identical on the parent and is left unchanged.

The full active import closure has 203 sources: the new producer and audit, the three donor owners, and 198 other accepted dependencies already identical remotely. All 212 parent-present sources in the larger 217-source gate binding match the parent. None of this closure imports the held tensor-identification owner; no substitute implementation is introduced.

## Checked evidence

The new producer passed at 20:20:35 UTC and the exact four-name audit at 20:20:55 UTC on 2026-10-16; the gate completed at 20:20:56 UTC. Both setup and compiler calls exited zero, and compiler stderr is empty. Setup stderr retains eight replayed warnings from existing dependencies; their exact locations and evidence hashes are recorded in the receipt.

The audit covers the actual meeting-ideal line theorem, locallyRankOne_twistDown, the prior weighted Euler theorem, and the combined endpoint. All four reports use only propext, Classical.choice, and Quot.sound, with no sorryAx. The new source passed unchanged. All fourteen producer artifact hashes and 201 active accepted dependency receipts were rechecked. Compiled artifacts are excluded from publication.

The receipt also preserves the preparation-cap incident and its approved successor; this is allocation history, not a proof repair. Earlier gate-admission-pending labels describe preparation before the successful executions. See the [compact checked receipt](../../verification/faltings-native-meeting-kernel-line-euler-20261016/CHECKED_RECEIPT.json) and [exact audit output](../../verification/faltings-native-meeting-kernel-line-euler-20261016/OriginalVerticalFibreKernelLineEulerAudit.log).

## Remaining identification and global obligations

The actual meeting ideal and the literal Euler kernel are now both locally rank one, with the same complete weighted Euler increment. Still missing is a sheaf isomorphism I_W ⊗ L ≅ ker(L → a_*a^*L) compatible with the actual ideal multiplication and kernel inclusion on the same W = E_v and X_v. This checkpoint neither proves that tensor identification nor positive-twist cancellation, and it does not supply global ideal-pullback gluing.

The carrier is not identified with an individual-component insertion carrier. Individual-component zero-scheme/cycle comparison, component curve-RR and adjunction, principal-divisor/global arithmetic RR assembly, intrinsic constant-field degrees, higher vanishing, and actual determinant/analytic metric constructions remain open. No full arithmetic RR, whole-branch build or CI pass is claimed.
