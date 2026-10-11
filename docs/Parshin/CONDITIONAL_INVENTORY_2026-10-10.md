# Parshin conditional results: filtered inventory (10 October 2026)

Scope: `RequestProject/Parshin/**` on `codex/parshin-ramification`, after merging the
Picard/Parshin memo branches, `claude/dazzling-hypatia-rr4nof` (LooseEnds), and
Codex's commits through `32c3fd0`. The 45 declarations that describe themselves as
conditional were classified; items with nothing to act on are listed under section 3
and removed from the working set.

## 1. Filled in (verified by `lake build`, axioms: propext, Classical.choice, Quot.sound)

| Declaration | What was done |
|---|---|
| `PrymM3.packet_finrank_189` | Index cardinality discharged: `NonzeroTwoTorsion` (nonzero points of `(ℤ/2)⁶`), `card_nonzeroTwoTorsion : … = 63`, `packet_finrank_189_of_two_torsion`. Remaining input: the rank-3 Hodge blocks. |
| `IterationFortyTwo.finite_place_saving` | Non-vacuity: `oddPlaceExample` realizes the residue data; `finite_place_saving_example`. Identification with an actual Picard family remains external. |
| `CorrelatedWedge.ordered_constant_of_mass_conversion` | Docstring corrected: the all-function/subset conversion is proved (`LooseEnds.PluckerCounting`); only `hq` (ratio `1/1728`) remains. |
| `Petri_branch_2`, `PetriTraceDuality` `composite_full_content` | Docstring corrected: the only hypothesis is `IsUnit (12 : R)`. |
| `PicardInvariantNormalization.completedCoverMap_injective` | Docstring points to Codex's source-unit theorem `PicardCompletedCharacters.completed_cover_injective` (assumes only `s` left-regular). |
| `IterationTwentyEight.petri_power_length`, `PicardCanonicalPetri.petriLine_length`, `PicardXLH` length | DVR identification now proved (`LooseEnds.weighted_petri_uniformizer_pow`, `LooseEnds.ord_eq_addVal`); docstrings updated. |
| Theorem B Petri cokernel length | `LooseEnds.actual_petri_cokernel_addVal`: length `2 · v(s)`. |
| Ramification complement | Exact identities: `LooseEnds.ConductorComplement`. |
| Actual completed-node domain | `PicardNodeWeierstrass.completed_node_domain_complete_local_pid`: complete local PID, nonzero `s` in its maximal ideal, and `2 ≠ 0`. Actual coefficient-series completeness is constructed from base-ring completeness. Frozen audit: 52 declarations, 8 producers, standard three axioms. |

Codex's own fill-ins in the same period (not ours): `PicardNodeWeierstrass.completed_node_domain_of_complete`
(`IsDomain (SeriesNode s)` for a complete local PID, `s ≠ 0`, `s` in the maximal ideal, `2 ≠ 0`); `PicardCompletedIntegralClosure.completed_cover_conductor`
(`s⁴ · SeriesNode s` lies in the cover image, no injectivity/domain/grading/normality
premise); `PicardInvariantNormalization2.completedBaseMap_injective`; `PicardCompletedCharacters.completed_cover_injective`.

Duplicates: `LooseEnds.completedBaseMap_injective` and `LooseEnds.completedCoverMap_injective_of_nzd`
independently prove the same statements as Codex's two theorems above. Both are kept as cross-checks;
the Codex versions are canonical.

## 2. Not yet closed inside the Lean development

- **Hensel cube root** `γ ∈ B₀ˣ`, `γ³ = (1 − q²)H(z)`: needed for Theorem A's cube unit; not constructed.
- **Stable model, relative dualizing sheaf, global codimension-one extension** (Theorems A/B
  global geometry): local algebra is in Lean; the global Scheme is not.
- **Normality of `SeriesNode s`** (for the DVR node): not proved. (Domain: proved by Codex for complete local PIDs, see section 1.)

## 3. Filtered out: nothing I can do in this repository

Each entry is a conditional consumer whose missing input is external or geometric.

- **External theorems or conjectures, not in Mathlib:** Yu's p-adic logarithmic forms
  (`FixedSExcess.fixed_exceptional_bound`); Roth's theorem (`PrymRothSlope`:
  `actual_boundary_roth_proximity`, `actual_sharp_endpoints_from_roth`,
  `pencil_defect_upper`, `ratio_liminf_limsup`); field Vojta
  (`FermatVojta.standard_contact_field_vojta_descent`); Gauss–Bonnet for Arakelov metrics
  (`IterationTwenty.scalar_mean`); GRR (`PrymKernelComparison.genus_three_class_ledger`);
  Bost's genus-2 δ formula (`LooseEnds.genus_two_seven_fifths`); a Wieferich-type saving
  (`OrderStrataWieferich.saving_to_radical`); Zsigmondy's theorem for base 5
  (`OrderStrataWieferich.divisor_sensitive_bound` via `PrimitiveOrderInput`; not in the
  pinned Mathlib, and proving it is a separate cyclotomic project).
- **Arithmetic Noether / height / Hodge / BMY comparisons:** `IterationForty.picard_defect_bound`,
  `PicardXLH.exact_defect_budget`, `IterationNineteen.complementary_measure_delta_gate`,
  `IterationNineteen.delta_only_bound`, `PicardXLF.noether_defect_identity`,
  `short_cut_round.picard_canonical_bound`, `PrymDoubleConicPell.conditional_pell_ratio_limit`,
  `HodgePatch.c3_bmy_of_single_patch`, `HodgeUniform.strict_bmy_above_height`,
  `IterationSixteen.fixed_conditional_margin`, `IterationFifteen.pencil_conditional_gap`.
- **Geometric producers (sections, plumbing data, analytic limits, metric identifications):**
  `PrymAdelicPacket.degree_upper_from_common_section`, `PrymAdelicPacket.four_packet_boundary_class_one_node`,
  `PrymOneNodeBosonization.zero_mode_insertion_limit`, `PrymSeparatingRR.separating_rr_pipeline`,
  `PrymOneNodeRealization.metric_profile`, `PrymBoundaryAnalytic` (three asymptotics),
  `PrymCorrelatedPacket.rank_normalized_mixed_metric_correction`,
  `IterationThirtyOne.mixed_order_budget` (graph λ formula and order bound are inputs),
  `IterationFortyTwo.*` geometric transfer, `IterationTwentyOne.primitive_discriminant_of_ciani`
  (Ciani/GL₃ comparison), `PrymCommonCover.normalized_degree64_product` (pullback comparison),
  `OrderStrataWieferich.divisor_sensitive_bound` (see above).
- **Inputs of the form `hq` and `hproduct`:** `CorrelatedWedge` normalization (`1/1728`, the Picard
  normalization constant) and `PrymCommonCover` (pullback multiplication) are geometric inputs.

## 4. Labels checked and correct as they stand

`explicit_radical_bound`, `arbitrarily_deep_contact`, `AffineFermat`, `uniform_upper_bound_iff`,
`diagnostic_unbounded`: the claims are unconditional or are genuine equivalences/separations;
the word "conditional" or "unconditional" in their docstrings is accurate.

## 5. Archive

Documents from `iteration-7-sparkie-s5a-serre` and `iteration-8-aristotle-s5b-canonical` are in `archive/` (see `archive/README.md`). Their Lean sources and verification logs remain only on those two branches.

## 6. Process notes

- Build verification of the touched modules: `lake build` of `RequestProject.Parshin` plus
  the Codex audit modules and `LooseEnds.FillIns`, with the audits passing their kernel checks.
- The rest of Section 3 cannot be closed without the external inputs named above.
