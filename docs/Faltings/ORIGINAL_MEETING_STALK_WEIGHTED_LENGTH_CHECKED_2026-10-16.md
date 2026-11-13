# Checked weighted length of the actual horizontal–vertical meeting stalk

Date: 2026-10-16. Parent: `7d2f717307321a4239410ea2f5fcd4c9a1665030`, existing `codex/faltings-branch`.

## New checked geometric identity

For a number field `K`, the existing `ProjectiveFlatRelativeCurve C`, a relative effective Cartier divisor `E` of `C.f`, an arithmetic height-one prime `v`, and a point `z` of the actual horizontal–vertical meeting fibre `W`, put `k = κ(v)` and `B = O_{W,z}`. The theorem `ArithCoh.Faltings.Calculus.originalHorizontalVerticalMeeting_stalk_finrank_eq_localLength_mul_residue_finrank` proves

`(dim_k B : ℕ∞) = original surface local intersection length at z * (dim_k (W.residueField z) : ℕ∞)`.

The independent vector-space dimension uses the actual structure map `W → Spec k`, its map to global sections, and the germ into `B`. The actual meeting residue field receives the inherited quotient algebra. Finiteness of `B` is derived from the existing `originalHorizontalVerticalMeeting_stalk_finite`, so no new stalk-finiteness or dimension/length hypothesis is added. The length remains in extended natural numbers.

## Actual surface action and length transport

Let `A` be the original surface stalk at the image of `z`, and let `I` be the supremum of the actual horizontal and vertical stalk ideals. The existing checked quotient equivalence `A/I ≃+* B` and the literal surjective map `A → B` give a semilinear bijection. Its submodule order isomorphism proves `length_A(A/I) = length_B(B)`. The previously checked finite-local-algebra formula then yields the displayed equality.

This closes the actual meeting-stalk scalar action and the surface-module/local-algebra length transport needed for this weighted formula. No `κ(v)`-algebra is assumed on the original surface stalk `A`. There is no assumed singleton support or identification of `Γ(W,O_W)` with a single stalk.

## Validation and retained repair

The final producer passed at 18:31:07 UTC and the exact five-name audit at 18:31:25 UTC on 2026-10-16; the gate completed at 18:31:27 UTC. Both compiler exits are zero and compiler stderr is empty. Setup stderr retains only a replayed `unnecessarySimpa` linter warning from the existing `ClosedImmersionStalkKernel`; it is not reported as empty. The five axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. All fourteen accepted producer artifact hashes were rechecked; compiled artifacts are excluded from publication.

The initial attempt failed to infer the residue-field module instance behind the scheme alias. The only repair consists of two explicit inherited `Algebra k (W.residueField z)` annotations, one in the statement and one in the proof. They expose the same quotient action; assumptions, imports and heartbeat bound are unchanged. The failed terminal, log, source and repair diff remain pinned in the receipt.

The active project import closure has 29 sources: this producer and audit, plus 27 already accepted dependencies whose source bytes match the parent. All 183 retained sources in the larger immutable gate binding also match the parent. No donor or compatibility facade is added. See the [compact checked receipt](../../verification/faltings-meeting-stalk-weighted-length-20261016/CHECKED_RECEIPT.json) and [exact audit output](../../verification/faltings-meeting-stalk-weighted-length-20261016/OriginalMeetingStalkWeightedLengthAudit.log).

## Remaining joins

The degree on the right is still that of the actual meeting residue field `W.residueField z`, with its displayed `k`-action. Matching it to the existing original surface residue field and its scalar action remains separate. A global finite-support decomposition is still needed before summing stalk dimensions or identifying the global zero-scheme degree with these local contributions. Finiteness alone does not identify global sections with one stalk.

Joining that global degree to the checked canonical-kernel Euler insertion identity, identifying the kernel with the intended Cartier/inverse-ideal tensor line, and the cycle/intersection, principal-divisor and global RR assembly remain open. Intrinsic constant-field extension degrees, higher component vanishing, geometric adjunction and actual determinant/analytic metric constructions remain separate obligations. The prior uncompiled compatibility facade is unchanged. Full arithmetic RR, a whole-branch build and a CI pass are not claimed.
