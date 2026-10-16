# Checked Cartesian square for the actual horizontal–vertical meeting

Date: 2026-10-16. Parent: 58b0ca02b5d35c92a57be49d5e79f23e21124916, existing codex/faltings-branch.

## Actual geometric comparison

For a number field K, the existing ProjectiveFlatRelativeCurve C, a relative effective Cartier divisor E of C.f, and any point v of Spec(O_K), the checked theorem ArithCoh.Faltings.Calculus.originalHorizontalVerticalMeeting_isPullback proves that the existing meeting scheme W = E_v, with its literal maps to E and the full vertical fibre X_v, is the scheme-theoretic pullback of E → X and X_v → X.

The checked definition originalHorizontalVerticalMeeting_pullbackIso supplies the canonical isomorphism W ≅ E ×_X X_v. Its two checked projection identities, originalHorizontalVerticalMeeting_pullbackIso_hom_fst and originalHorizontalVerticalMeeting_pullbackIso_hom_snd, show that this isomorphism preserves the original maps to E and X_v exactly.

The proof uses the existing defining pullback squares over the arithmetic base and pullback pasting. It retains the actual schemes and their nilpotents. No reducedness, flatness of the residue field, or extra height-one hypothesis is introduced: v can be any base point.

## Checked evidence

The producer passed at 19:33:36 UTC and the exact four-name audit at 19:33:49 UTC on 2026-10-16; the gate completed at 19:33:50 UTC. This gate passed on its first attempt, without repair or retry. Both setup and compiler calls exited zero, and both setup and compiler stderr are empty. All four axiom reports use only propext, Classical.choice, and Quot.sound, with no sorryAx.

The active import closure contains ten project sources: this producer and audit plus eight accepted dependencies, all eight byte-identical to the parent. All 192 retained sources in the larger immutable gate binding also match the parent. The fourteen accepted producer artifact hashes and the eight active dependency receipts were rechecked. No donor sources or compiled artifacts are published.

See the [compact checked receipt](../../verification/faltings-horizontal-meeting-cartesian-20261016/CHECKED_RECEIPT.json) and [exact audit output](../../verification/faltings-horizontal-meeting-cartesian-20261016/OriginalHorizontalVerticalMeetingCartesianAudit.log).

## What this closes and what remains

The actual Cartesian square and its projection-preserving comparison are now checked. This supplies the geometric square needed for the next native ideal comparison. The native affine kernel/tensor equivalence and its actual inclusion formula remain to be proved; this checkpoint does not establish that the full-fibre meeting ideal is locally rank one or identify the Euler restriction kernel with the desired Cartier/invertible twist.

The previously checked full-fibre Euler/global weighted-sum identity remains intact. The separate individual-component zero-scheme/cycle comparison, component curve-RR and adjunction, principal-divisor/global arithmetic RR assembly, intrinsic constant-field degrees, higher-cohomology vanishing, and actual determinant/analytic metric constructions remain open. No full arithmetic RR, whole-branch build or CI pass is claimed.
