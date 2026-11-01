# Checked local rank one of the actual horizontal meeting ideal

Date: 2026-10-16. Parent: 9693dbfbbf3b423f8ea9173d4c37cb392fcc4a77, existing codex/faltings-branch.

## Actual ideal sheaf with genuine local frames

For a number field K, the existing ProjectiveFlatRelativeCurve C, a relative effective Cartier divisor E of C.f, and any point v of Spec(O_K), the checked theorem ArithCoh.Faltings.Calculus.originalHorizontalVerticalMeeting_ideal_locallyRankOne proves

LocallyRankOne (immersionIdealSheaf (originalHorizontalVerticalMeetingToVerticalFibre C E v)).

This is the ideal sheaf of the actual meeting m : E_v → X_v on the full scheme-theoretic fibre. Local rank one is proved from C, E and v; it is not an additional input. The theorem keeps the actual meeting scheme and its native ideal. No residue-field flatness, reducedness, replacement carrier or extra height-one assumption is introduced.

## From the native chart comparison to local frames

The proof derives closed immersion of m from the checked Cartesian square. On inverse images of affine surface opens, the accepted native kernel/tensor equivalence is converted to an isomorphism of sheaves using idealAffineTildeIso and affineTildePullbackIso. The actual section map supplies the commutative affine square, so the comparison is with the restriction of the genuine pullback of the original horizontal ideal.

For each point of X_v, E.cartier supplies a local frame around its image in X. The proof refines that neighborhood to an affine surface open, forms its affine inverse image, and transports the native ideal comparison from the affine spectrum back to the literal open subscheme via isoSpec. Pullback of the original Cartier frame then gives the required local frame of the actual meeting ideal.

These local comparisons suffice for LocallyRankOne. Compatibility of all chart comparisons under restriction and a global ideal-sheaf isomorphism are not claimed.

## Validation and minimal repair

The final producer passed at 20:09:54 UTC and the exact four-name audit at 20:10:08 UTC on 2026-10-16; the gate completed at 20:10:09 UTC. All setup and compiler exits are zero, and compiler stderr is empty. Setup stderr retains two replayed warnings from existing dependencies: RestrictionPushforward.lean:29:52 and CoherenceDescent.lean:40:0. Their exact evidence is pinned.

The four axiom reports cover the accepted native affine kernel equivalence, the two tilde/pullback comparison owners, and the new local-rank-one theorem. All use only propext, Classical.choice, and Quot.sound, with no sorryAx.

The initial producer attempt failed because the local abbreviation j for the actual fibre inclusion was not normalized in the affine-square proof. The sole source repair adds j to the existing simp-only list. The complete failed and final sources differ only by that one normalization token; the public statement, native scalar actions, imports, hypotheses, private comparison, frame-descent route and default heartbeat settings are unchanged. The initial failure, diagnostics, partial setup and exact diff remain pinned. Earlier source-only/uncompiled labels describe preparation before the successful final executions.

The active closure contains 41 project sources: this producer and audit plus 39 accepted dependencies, all 39 byte-identical to the parent. All 209 retained sources in the larger gate binding also match the parent. The fourteen producer artifact hashes and 39 active dependency receipts were rechecked. No donor sources or compiled artifacts are published. See the [compact checked receipt](../../verification/faltings-native-meeting-local-frames-20261016/CHECKED_RECEIPT.json) and [exact audit output](../../verification/faltings-native-meeting-local-frames-20261016/OriginalHorizontalMeetingLocalFramesAudit.log).

## Remaining joins

Local rank one of the actual full-fibre meeting ideal is now closed. Global gluing/naturality of the comparison with the pulled-back horizontal ideal remains open. Identifying the actual Euler restriction kernel for a line sheaf with the intended Cartier/invertible twist is also a separate remaining step.

The checked full-fibre Euler/global weighted-sum identity is unchanged. Its carrier is not identified with an individual-component insertion carrier. Individual-component zero-scheme/cycle comparison, component curve-RR and adjunction, principal-divisor/global arithmetic RR assembly, intrinsic constant-field degrees, higher vanishing, and actual determinant/analytic metric constructions remain open. No full arithmetic RR, whole-branch build or CI pass is claimed.
