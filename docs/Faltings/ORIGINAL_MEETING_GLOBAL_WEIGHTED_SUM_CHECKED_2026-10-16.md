# Checked nonreduced global weighted sum for the actual full-fibre meeting

Date: 2026-10-16. Parent: `e1bf781e6c5bce1845a2150d860ea805818d36b6`, existing `codex/faltings-branch`.

## New checked global identity

For a number field `K`, the existing `ProjectiveFlatRelativeCurve C`, a relative effective Cartier divisor `E` of `C.f`, and an arithmetic height-one prime `v`, let `W` be the actual fibre of the horizontal Cartier scheme over `v`, and let `k = κ(v)`. Thus `W` is the meeting with the full vertical fibre, rather than a chosen individual vertical component. The theorem `ArithCoh.Faltings.Calculus.originalHorizontalVerticalMeeting_sections_finrank_eq_sum_localLength_mul_surfaceResidue_finrank` proves

`(dim_k Γ(W,O_W) : ℕ∞) = Σ z∈W, original surface local intersection length at z * ([κ(x_z) : κ(C.f x_z)] : ℕ∞)`,

where `x_z` is the actual image of `z` on the original surface. The left side is the independently defined coordinate-algebra dimension with the actual structure-map action. The sum includes every meeting point and retains the original surface local lengths, including nilpotent intersection multiplicities. No new finiteness, reducedness, singleton-support or dimension-sum assumption is introduced; the lengths remain in extended natural numbers.

## Nonreduced decomposition and actual scalars

The actual section ring `R = Γ(W,O_W)` is finite and Artinian, and its prime spectrum is discrete. `PrimeSpectrum.toPiLocalization_bijective` decomposes the entire ring into the product of its localizations. The factors are local rings, not residue fields, so this step preserves nilpotents.

The affine spectrum equivalence reindexes the factors by the actual points of `W`. The affine stalk localization equivalences identify the resulting map with the literal global germ map. Its `k`-linearity is proved directly from germ composed with the actual `baseHom`, giving a linear equivalence between the global sections and the product of all actual stalks. Finrank of a finite product is the sum of stalk finranks; the previously checked local formula supplies each original surface length and residue-degree factor.

No base-residue-field algebra is imposed on the original surface stalk, and global sections are not identified with one selected stalk. The final module has one public endpoint; its three helpers remain private.

## Validation and preserved repair

The final producer passed at 18:56:05 UTC and the exact five-name audit at 18:56:21 UTC on 2026-10-16; the gate completed at 18:56:22 UTC. Both compiler exits are zero and compiler stderr is empty. Setup stderr retains the replayed `unnecessarySimpa` linter warning from the existing `ClosedImmersionStalkKernel`. All five axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. All fourteen accepted producer artifact hashes were rechecked; compiled artifacts are excluded from publication.

The initial attempt failed because an outer let blocked rewriting the germ-map goal and a private finite-point helper appeared in a public signature. The accepted repair adds an explicit typed goal and inlines the same finite-point proof in that signature. Assumptions, imports and heartbeat bound are unchanged. The failed execution/source and superseded public-helper draft remain pinned locally; neither unfinished source is published.

The active project closure has 31 sources: the new producer and audit, plus 29 accepted dependencies whose source bytes match the parent. All 187 retained sources in the larger immutable gate binding also match the parent. No donor or compatibility facade is added. See the [compact checked receipt](../../verification/faltings-meeting-global-weighted-sum-20261016/CHECKED_RECEIPT.json) and [exact audit output](../../verification/faltings-meeting-global-weighted-sum-20261016/OriginalMeetingGlobalWeightedSumAudit.log).

## The Euler join still requires the same scheme

The nonreduced global support decomposition and weighted dimension sum are now checked for this actual `W`. The preceding Euler insertion theorem concerns a finite closed zero scheme `Z` on an individual original vertical component `D`. The present `W` is the horizontal Cartier scheme meeting the full vertical fibre. These are not silently identified, and the new formula cannot simply be substituted for `Γ(Z,O_Z)` without the appropriate scheme identification or a separately proved compatible version of the result.

After that geometric join, the canonical restriction kernel still needs identification with the intended Cartier/inverse-ideal tensor line. Cycle/intersection and principal-divisor comparisons, global RR assembly, intrinsic constant-field extension degrees, higher component vanishing, geometric adjunction and actual determinant/analytic metric constructions remain open. The blocked vanishing route and earlier uncompiled compatibility facade are unchanged. Full arithmetic RR, a whole-branch build and a CI pass are not claimed.
