# Parshin conditional-results inventory (10 October 2026)

Scope: `RequestProject/Parshin/**` on `codex/parshin-ramification` after merging
the Picard/Parshin memo branches and `claude/dazzling-hypatia-rr4nof`
(LooseEnds). Scan: docstrings containing conditional-style vocabulary were
extracted from all Parshin Lean files (625 hits on the broad vocabulary), and
the 45 declarations that describe themselves as conditional were classified.

The broad vocabulary is noisy: "hypothesis" appears in many unconditional
proofs. The explicit-conditional list below is the reliable subset.

## 1. Fixed in this pass

| Declaration | Before | After |
|---|---|---|
| `PicardInvariantNormalization.completedCoverMap_injective` | unchanged: needs `IsDomain (SeriesNode s)`, a graded target, injective base map, homogeneous unit, and a target-side unit | new source-unit theorem `LooseEnds.completedCoverMap_injective_of_nzd` (needs only `s ∈ nonZeroDivisors R`, unit from the source `B₀`); the Theorem-A cube root is a source unit, so this is the case that matters |
| `LooseEnds.completedBaseMap_injective` | (new) | unconditional for every commutative ring |
| `PicardCompletedIntegralClosure.completed_cover_conductor` (Codex, `a90fde7`) | new | `s⁴ · SeriesNode s` lies in the completed cover image, with no injectivity, domain, grading or normality premise (merged in the next step) |
| `CorrelatedWedge.ordered_constant_of_mass_conversion` | docstring said conditional on the all-function/subset conversion | conversion proved (`LooseEnds.fullMinorMass_eq_factorial_mul_packetMass`); packet-level constant `LooseEnds.ordered_constant` has no conversion premise. Remaining input: the ratio `1/1728` |
| `IterationTwentyEight.petri_power_length` | premise `IsSimpleModule (R ⧸ (s))` | premise discharged for DVR uniformizers by `LooseEnds.weighted_petri_uniformizer_pow` |
| `PicardCanonicalPetri.petriLine_length`, `PicardXLH` length docs | "DVR identification is a separate statement" | identification proved: `LooseEnds.ord_eq_addVal` |
| Theorem B Petri cokernel | length stated as `2 · Ring.ord` | `LooseEnds.actual_petri_cokernel_addVal`: length `2 · v(s)` |
| ramification complement (§§3–4 of the Parshin memo) | memo only | exact identities in `LooseEnds.ConductorComplement` |

Stale labels, now corrected or documented as unconditional:
`composite_full_content` (Petri_branch_2 and PetriTraceDuality) is unconditional
given `IsUnit (12 : R)`, which is a genuine characteristic hypothesis.
`explicit_radical_bound`, `arbitrarily_deep_contact`, `AffineFermat` say
"unconditional" and are unconditional.

## 2. Explicitly conditional declarations: classification

Classes:
- **E** external theorem or conjecture not in Mathlib;
- **N** Noether / height / Hodge comparison (arithmetic BMY gate);
- **G** geometric producer (stable model, sections, metrics, analytic limits);
- **L** stale label or unconditional, see section 1.

| Declaration | File | Class | Remaining input |
|---|---|---|---|
| `fixed_exceptional_bound` | FixedSExcess/Reduction | E | Yu, p-adic logarithmic forms |
| `actual_boundary_roth_proximity`, `actual_sharp_endpoints_from_roth`, `pencil_defect_upper`, `ratio_liminf_limsup` | PrymRothSlope | E | Roth's theorem |
| `standard_contact_field_vojta_descent` | FermatVojta/Results | E | field Vojta conjecture |
| `scalar_mean` | IterationTwenty/EnergySlack | E | Gauss–Bonnet for the Arakelov metric |
| `genus_three_class_ledger` | PrymKernelComparison/Ledger | E | GRR (not proved) |
| `genus_two_seven_fifths` | LooseEnds/LedgerRelations | E+N | Bost-type δ formula; norm bounds |
| `saving_to_radical` | OrderStrataWieferich/Ledger | E | independent Wieferich saving |
| `picard_defect_bound` | IterationForty/DefectBudget | N | same-model height, boundary, δ, Noether |
| `exact_defect_budget` | PicardXLH/Budget | N | Hodge-degree and Noether identities |
| `complementary_measure_delta_gate`, `delta_only_bound` | IterationNineteen | N | Noether; stable boundary |
| `noether_defect_identity` | PicardXLF/Defect | N | height, boundary, Noether identifications |
| `picard_canonical_bound` | short_cut_round/Growth | N | Noether (`hNoether`) and height (`hS`) identities |
| `conditional_pell_ratio_limit` | PrymDoubleConicPell/Noether | N | finite, Hodge, δ inputs |
| `c3_bmy_of_single_patch`, `strict_bmy_above_height` | HodgePatch, HodgeUniform | N | arithmetic and metric identifications; Gram bound |
| `fixed_conditional_margin`, `pencil_conditional_gap` | IterationSixteen, IterationFifteen | N | named arithmetic/analytic identities |
| `four_packet_boundary_class_one_node`, `degree_upper_from_common_section` | PrymAdelicPacket | G | boundary class; section gluing |
| `zero_mode_insertion_limit` | PrymOneNodeBosonization | G | simultaneous quadratic limits |
| `packet_finrank_189` | PrymM3/PacketImage | G | 63-element index set, 3-dimensional blocks |
| `finite_place_saving` | IterationFortyTwo | G | geometric transfer |
| `separating_rr_pipeline` | PrymSeparatingRR | G | trace and extending RR comparisons |
| `metric_profile` | PrymOneNodeRealization/MetricProducer | G | `OneNodePlumbingData` structure (label stale, see text) |
| `mixed_order_budget` | IterationThirtyOne | G | graph λ formula; primitive-section order |
| `divisor_sensitive_bound` | OrderStrataWieferich/Primitive | G | prescribed-order producer |
| `rank_normalized_mixed_metric_correction` | PrymCorrelatedPacket | G | geometric metric comparison |
| `full_delta0_metric_asymptotics`, `ordinary_delta0_metric_asymptotics`, `delta1_metric_asymptotics` | PrymBoundaryAnalytic/WeightedProfiles | G | explicit matrix limits |
| `primitive_discriminant_of_ciani` | IterationTwentyOne/CianiAlgebra | G | Ciani discriminant / GL3 comparison |
| `normalized_degree64_product` | PrymCommonCover/Characters | G | standard pullback multiplication comparison |
| `ordered_constant_of_mass_conversion` | CorrelatedWedge/Normalization | L (fixed) | only `1/1728` |
| `composite_full_content` | Petri_branch_2, PetriTraceDuality | L | `IsUnit 12` |
| `uniform_upper_bound_iff` | SzpiroShadow/Defect | genuine equivalence | bounded-error input |
| `diagnostic_unbounded` | PicardReducedBoundary/Growth | keeps comparison separate | none for the stated claim |
| `explicit_radical_bound`, `arbitrarily_deep_contact`, `AffineFermat` | OrderStrataWieferich, PicardReducedBoundary, FermatVojta | L | unconditional (label stale) |
| `ordered_constant` | LooseEnds/PluckerCounting | L | unconditional |

## 3. Blockers that remain open (no fix in this pass)

1. **Arithmetic Noether / BMY gate (class N).** The Noether identity, stable height
   comparison and δ comparison are inputs everywhere they appear. A
   geometric construction of the stable model with its metrics is needed to
   discharge them.
2. **Theorem A / B global geometry (class G).** Stable model over the DVR,
   relative dualizing sheaf and codimension-one extension. Lean has the local
   algebra; the global Scheme is not constructed.
3. **Node-ring domain and normality.** `IsDomain (SeriesNode s)` is used by
   `completedCover_domain` and `completedFractionMap_surjective`. The
   cover-injectivity premise is already removed (section 1). The domain
   statement is true for `s = ε π^n` but is not yet proved in Lean.
4. **Hensel cube-root producer.** Theorem A needs `γ ∈ B₀ˣ` with `γ³ = (1−q²)H(z)`.
   Requires a henselian/complete-local argument on `B₀`, not yet written.
5. **Prop. 9.6 index/contact comparison** (`ThicknessErratum.reduced_hyperelliptic_ledger`).
   Only sketched in de Jong's paper; kept as an explicit input.
6. **External theorems (class E).** Yu, Roth, field Vojta, Gauss–Bonnet, GRR,
   Bost's δ formula, Wieferich saving. None is in Mathlib. They stay as named
   inputs, not as hidden axioms.

The conditional theorems in class G and N are correct conditional consumers;
their conclusions are valid given the named inputs. They are not "fixed" by
this pass, and the inventory should be read that way.
