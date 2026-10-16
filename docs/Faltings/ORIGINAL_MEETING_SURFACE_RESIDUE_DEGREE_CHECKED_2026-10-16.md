# Checked local weighted length with the original surface residue-field degree

Date: 2026-10-16. Parent: `28f0b3d3ce1a13c6acb8b20c1c5f3ac191c241c7`, existing `codex/faltings-branch`.

## New checked local formula

For a number field `K`, the existing `ProjectiveFlatRelativeCurve C`, a relative effective Cartier divisor `E` of `C.f`, an arithmetic height-one prime `v`, and a point `z` of the actual horizontal–vertical meeting fibre `W`, put `k = κ(v)`, `B = O_{W,z}`, and let `x` be the image of `z` on the original surface. The theorem `ArithCoh.Faltings.Calculus.originalHorizontalVerticalMeeting_stalk_finrank_eq_localLength_mul_surfaceResidue_finrank` proves

`(dim_κ(v) B : ℕ∞) = original surface local intersection length at z * ([κ(x) : κ(C.f x)] : ℕ∞)`.

The stalk dimension uses the actual finite-fibre structure map and germ, as in the preceding checked meeting-stalk theorem. The residue extension degree on the right is now the existing original surface degree, using `originalSurfaceResidueFieldAlgebra C x`. Both retain their native geometric scalar actions. Nilpotent intersection multiplicity remains in the original local length. No new finiteness, reducedness or local-formula hypothesis is added.

## Numerical residue-degree comparison

The checked surface quotient equivalence and its exact formula on quotient generators prove that the literal immersion stalk map is surjective. Lifting through the two residue quotients then proves surjectivity of the literal immersion residue-field map; field-hom injectivity makes it bijective. Thus the two actual residue fields have equal cardinalities.

The proof compares their native `card(base)^finrank` formulas, using the exact arithmetic base-prime cardinality formula. Since the finite base field has at least two elements, injectivity of exponentiation identifies the extension degrees numerically. Rewriting the previous weighted-length formula gives the displayed result.

This proves the numerical replacement needed for the local formula. It does not construct or claim a new base-scalar-intertwining residue-field equivalence. No `κ(v)`-algebra is placed on the original surface stalk, and no singleton support or global-sections-to-one-stalk identification is assumed.

## Validation

The unchanged producer and exact four-name audit passed on their first attempt at 18:39:25 and 18:39:44 UTC on 2026-10-16; the gate completed at 18:39:45 UTC. Both compiler exits are zero and compiler stderr is empty. Setup stderr retains a replayed `unnecessarySimpa` linter warning from the existing `ClosedImmersionStalkKernel`; it is not reported as empty. All four axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. All fourteen accepted producer artifact hashes were rechecked; compiled artifacts are excluded from publication.

The active project closure has 30 sources: the new producer and audit, plus 28 accepted dependencies whose source bytes match the parent. All 185 retained sources in the larger immutable gate binding also match the parent. No donor, aggregate facade or compatibility file is added. See the [compact checked receipt](../../verification/faltings-meeting-surface-residue-degree-20261016/CHECKED_RECEIPT.json) and [exact audit output](../../verification/faltings-meeting-surface-residue-degree-20261016/OriginalMeetingSurfaceResidueDegreeAudit.log).

## Remaining global joins

The original surface residue-degree factor is now established numerically in the actual local intersection formula. The global finite zero scheme still needs its actual nonreduced global-section decomposition into all local stalks and the resulting dimension sum. A field-only or reduced decomposition would lose the nilpotent multiplicities and does not fill this gap.

That global weighted sum must then be joined to the previously checked coordinate-algebra Euler insertion identity. Identifying its canonical restriction kernel with the intended Cartier/inverse-ideal tensor line remains separate. The cycle/intersection and principal-divisor comparisons, global RR assembly, intrinsic constant-field extension degrees, higher component vanishing, geometric adjunction and actual determinant/analytic metric constructions remain open. The earlier uncompiled compatibility facade is unchanged. Full arithmetic RR, a whole-branch build and a CI pass are not claimed.
