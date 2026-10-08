# Fixed-model proof coverage

The source is [source.md](source.md), copied from
`g3_fixed_model_realization_2026-10-07.md`. The Lean entry point is
`RequestProject/Parshin/PrymFixedModelRealization.lean`; `Audit.lean` records
the dependencies of the principal deductions. This is a formalization of
the deductions with the stated geometric realization inputs. It is not an
end-to-end construction of the pencil as a stable arithmetic family.

| Source argument | Lean implementation |
| --- | --- |
| Regular-pair incidence equation and Rees presentation | `ReesPencil` |
| Actual surface base ideal, local maximal-ideal generators at all eight geometric basepoints, original-coordinate equivalence and instantiated Rees presentation | `BasepointSurface`, `BasepointLocal`, `BasepointCoordinates`, `BasepointCensus`, `BasepointProducer` |
| Surface blow-up intersection consequences, including relative canonical square 10 | `Intersection` |
| Sections of the actual coefficient sheaf multiply into its tensor square | `GeometricPiecesCore` |
| Koszul/adjunction comparison yields Petri coordinates `s` and `1` | `GeometricPiecesCore` |
| Frozen-equation nonvanishing, first finite equation regularity, vertex exclusion and nonzero-parameter quotient overlap | `GeometricPiecesFrozen` |
| Actual elimination for nonzero parameters and monicity over the central conic quotient; full defining-equation regularity over every field parameter | `GeometricPiecesElimination`, `GeometricPiecesCentral` |
| Residue naturality yields Hodge and bicanonical transition determinants | `GeometricPieces` |
| Actual graph image and relative normalization, properness, dominance, valuative lifts and flatness over the integers | `GraphNormalization` |
| Height-one rational equations, vertical support and normal effectivity | `VerticalCartier` |
| Actual Dedekind valuations and section/frame comparison | `TraitComparison` |
| Number-field prime ideals, ramification, inertia and integer-section orders | `TraitComparisonNumberField` |
| Uniform constants chosen before the number field and parameter | `NumberFieldClosure` |
| Homogeneous boundary polynomial, global metric ratio and compact rational parameters | `CompactRational`, `CompactRationalTraits`, `CompactRationalNumberField` |
| Noether closure, limiting slope and corrected literal Petri/Horikawa substitution | `Closure`, `TraitComparisonClosure` |

Finite support of the actual Cartier height-one orders and the geometric
section/frame identities are inputs; the coefficient finsupp is constructed
from these orders. Normal effectivity, the normalized
finite-place errors and the final height/discriminant/slope bounds are
deductions. Actual number-field identities give
`sum e_w f_w = [L:Q]`; the constants do not require a bounded extension degree.
The dyadic terms remain in the fixed error constant.

The rational-parameter argument uses a positive continuous metric ratio on
the degree-three Hodge line. It does not use `u^3` as a nonvanishing section
at `u=0`. Homogenization proves the boundary scaling of degree 26, and the
Fubini–Study and maximum heights differ by at most `log(2)/2`.
Compact projective loci are represented by compact unit-vector lifts in
the real plane; the quotient topology on the projective line is not newly
constructed here.

The Horikawa argument uses the literal multiplication index
`I = Hyp + 2 D1`. With `D = D0 + D1`, substitution gives
`W = D/3 + 4 I/3 + Phi`; the separating correction cancels. The older
conditional consumer is not silently applied with `I` in place of `Hyp`.

## Remaining geometric realization

Transport of the actual Hodge metric through the geometric line comparison,
including trace normalization, is a realization input. No Quillen isometry
is deduced from an algebraic line identification.

The general proper-stack cover, finite normalization, cohomology/base-change,
adjunction and arithmetic Noether statements remain explicit standard
foundations. Several additional obligations belong to this particular
pencil: constructing the stable weighted-Proj family and identifying its
scheme charts, instantiating the sheaf comparison and residue diagrams,
and constructing the global Cartier pairs.

The M12 iteration now discharges the different assertion concerning the
surface pencil generators `(q,w)`. `BasepointSurface` proves their regularity
in the explicit hypersurface ring, and `BasepointLocal` proves that their
images generate the actual localized maximal ideal at every octavic root.
`BasepointCoordinates` constructs an equivalence with the original affine
surface equation and proves that every projective basepoint has `Z != 0`.
`BasepointProducer` connects these results to the repository equations and
identifies their normalized solution set with exactly eight distinct roots.
The existing Rees consumer is instantiated on this base ideal, with no
regularity premise. This is stronger than the older ambient defining-equation
regularity, but does not construct the global stable family or its direct
images. [M12_STATUS.md](M12_STATUS.md) lists the precise remaining bridges.

Likewise, a whole-characteristic-zero-fibre identification is stronger than
an agreement of function fields, and is explicitly required. Proper valuative
lifts alone do not supply the global `Spec O_L` section: the actual field
point, compatible trait lifts and gluing must produce the section data used
by the number-field consumers.
The global boundary compatibility adapter now derives omitted-place
vanishing from exact Cartier pullback and section/frame identities at all
places. It constructs a finitely supported actual order function on all
prime/trait indices and identifies its normalized sum with the selected
mass. The geometric instances of those universal identities, and their
identification with the stable family's Cartier boundary, are still required.

Consequently the fixed-pencil numerical closure has been reduced to these
named geometric instances; no universal genus-three BMY inequality or global
Prym kernel-degree lower bound is claimed. A successful axiom receipt audits
the Lean proof, without discharging its theorem hypotheses.

Build receipts are generated under `.verification/fixed-model-build/` by
`scripts/build_fixed_model.py`. The source scan, ordinary Lake build and
axiom audit are separate checks.
