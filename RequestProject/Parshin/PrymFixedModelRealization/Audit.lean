import RequestProject.Parshin.PrymFixedModelRealization

/-!
# Formalization boundary and proof receipts

Source: `docs/Parshin/PrymFixedModelRealization/source.md`.

Proved deductions:
* A regular pair has the incidence presentation of its actual Rees algebra.
* The two frozen defining equations form a proper regular pair over every
  field parameter. Nonzero parameters use actual elimination; the central
  second equation remains monic over the conic coefficient quotient, without
  assuming that quotient to be a domain. This is separate from regularity
  of the pencil generators q,w on the double-plane surface at its basepoints.
* The actual Z=1 double-plane surface ring has a proved regular base
  pair q,w, with its Rees presentation instantiated. At every characteristic
  zero octavic root, its actual local ring has maximal ideal (q,w). An actual
  coordinate-ring equivalence identifies the translated and original frozen
  equations; every projective basepoint is in Z!=0, and the normalized
  solution set of the repository equations has eight distinct points.
  See BasepointAudit for the exhaustive dependency audit of this producer.
* Actual coefficient-sheaf sections multiply into the actual tensor square;
  generic Koszul/adjunction comparisons give the Petri coordinates s and 1.
* Residue naturality forces the actual local Hodge and bicanonical overlaps.
* The actual scheme-theoretic graph image and relative normalization build
  the comparison scheme. Finite normalization and proper ambient projection
  imply properness; integral source implies integrality; dominance implies
  surjectivity. Normal source section rings imply normal affine charts.
* Characteristic zero implies flatness over Z. Properness supplies unique
  actual valuative lifts, with both scheme-map compatibility identities.
* Full height-one local equations give normal effectivity. Generic-fibre
  units construct the vertical Cartier subgroup and the old comparison model.
* Actual Dedekind valuations and one common section give local comparison;
  fixed Weil coefficients imply uniform finite errors after e/f/d normalization.
* Actual number-field prime ideals and ramification/inertia give sum e f = d,
  including at 2. No bounded extension degree or vanishing dyadic error is used.
  Integer-section orders are also derived from ramification and prime-power
  factorization, rather than supplied as arbitrary real-valued data.
* Compactness of the global positive line-metric ratio gives metric bounds,
  including 0 and infinity. Homogenization gives rational-parameter boundary
  growth. The Noether consumer proves the h/D/W errors and limiting slope.
* Literal Petri = Hyp + 2 D₁ is respected in the Horikawa alternate proof.

Uninstantiated source-specific geometric obligations:
* The frozen weighted equations must be constructed as an actual stable
  family, with its scheme chart identifications, adjunction and global base change.
  `FiniteKoszulAdjunctionInput`, `InfinityKoszulAdjunctionInput` and
  `ResidueOverlapInput` expose the local comparison/naturality statements;
  they do not assert the final global E₁/E₂ splitting as fields.
  Adjunction is relative LCI adjunction on the vertex-avoiding ambient locus;
  a quasismooth weighted canonical formula alone does not cover nodal fibres.
  These are obligations for this pencil, not all consequences of a general
  foundation theorem. BasepointLocal now proves the previously missing
  local parameter condition from the surface equation and exact simple-root
  certificate; it does not construct the weighted-Proj atlas or identify
  that atlas with the global blow-up pencil.
  The section adapters use the actual curve-open ring Γ(X,W). Their use as
  relative direct-image bases over an affine parameter open also needs the
  connected-proper-family identification of this ring with the base ring,
  together with the actual Proj/cohomology, base-change and descent instances.
* Global Cartier-pair comparisons and the whole-family cohomology/descent
  instances still have to be obtained from the actual stable family.
* Field-point selection, compatible trait extensions and their gluing to a
  global Spec O_L section are not constructed by the valuative-lift theorem
  alone. The number-field consumers take the resulting section/pullback data.
  The global boundary adapter derives omitted-place vanishing and equality
  of its finitely supported all-prime/trait sum with the selected mass from
  universal exact local laws. The geometric instances of those laws and the
  actual stable-family boundary identification remain realization obligations;
  selected-prime compatibility alone is insufficient.

Explicit accepted general foundations:
* Proper stable moduli and EHKV Theorem 2.7 supply the finite scheme cover,
  its actual family and its two-fibre-product family isomorphism. These stack
  theorems are not presently instantiated inside mathlib's scheme category.
* Finite relative normalization over the excellent/Nagata base supplies
  `IsFinite g.toImage.fromNormalization`. `FullGenericFibreInput` records the
  WHOLE characteristic-zero fibre and factorization, rather than only a
  function-field comparison or coarse-moduli equality.
* The scheme's Cartier group, gluing of its local rational equations and
  noetherian Cartier-to-Weil finiteness must instantiate `NormalCartierAtlas`
  and `FixedCartierComparisons`; global Cartier-pair identifications must be
  obtained from the actual family, not from prescribed scalar estimates.
* The Hodge metric, delta continuity, arithmetic Noether, boundary-node
  section interpretation and Petri/Hyp identity are standard geometric
  realization inputs. They are not uniform-error or desired-slope inputs.

Primary sources for these foundations:
EHKV https://arxiv.org/pdf/math/9905049 (Theorem 2.7);
Stacks https://stacks.math.columbia.edu/tag/0E9C (proper stable moduli),
https://stacks.math.columbia.edu/tag/0AVK (finite relative normalization),
https://stacks.math.columbia.edu/tag/035S (finite Nagata normalization),
https://stacks.math.columbia.edu/tag/0AVB (normal height-one intersection),
https://stacks.math.columbia.edu/tag/0E6N (relative dualizing sheaf);
de Jong https://arxiv.org/pdf/1711.02990 (Noether and Proposition 9.6).

These receipts audit dependencies of the Lean deductions. A receipt with
only Lean's standard logical axioms does not discharge their stated theorem
hypotheses or turn the uninstantiated geometric inputs into constructed data.
-/


#print axioms ArithCoh.Parshin.PrymFixedModelRealization.regular_pencil_rees_kernel
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.regularPencilReesPresentation
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.pencilElimination_eq_zero_iff
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.polynomial_monic_regular_mod_constant
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.frozenDefiningEquationsRegularPair
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.frozenQuartic_regular_on_quadratic_quotient
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.frozenDefiningIdeal_ne_top
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.frozenDefiningEquationsReesPresentation
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.blowup_intersection_numbers
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.frozen_blowup_intersection_numbers
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.FiniteKoszulAdjunctionInput.quadraticMonomialMap_det
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.InfinityKoszulAdjunctionInput.quadraticMonomialMap_det
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.ResidueOverlapInput.hodgeTransition_det
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.ResidueOverlapInput.bicanonicalTransition_det
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.quadraticEquation_ne_zero
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.infinityEquation_ne_zero
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.quadraticEquation_isSMulRegular
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.finite_equations_exclude_vertex
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.frozenPencilOverlapEquiv
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.frozenPencilOverlapEquiv_w
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.graphNormalization_model
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.graphNormalization_affine_normal
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.graphNormalization_valuative_lift
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.graphNormalization_flat_over_integerBase
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.NormalCartierAtlas.vertical_normal_effective
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.FixedCartierComparisons.toFixedComparisonModel
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.integral_iff_all_sectionOrders_nonnegative
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.VerticalTraitRealization.vertical_mass_bound
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.TraitSectionRealization.local_comparison
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.numberField_extension_degree
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.integer_section_order_ramification
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.NumberFieldSectionLift.toTraitSectionRealization
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.numberField_section_noether_closure
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.actual_section_noether_closure
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.actual_section_noether_ratio_limit
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.actual_section_horikawa_closure
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.boundaryHomogeneousValue_log_normalize
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.compact_rational_trait_noether_closure
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.compact_rational_trait_noether_ratio_limit
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.compact_rational_numberField_noether_closure
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.RationalNumberFieldSectionLift.omitted_boundary_order_zero
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.RationalNumberFieldSectionLift.GlobalBoundaryTraitCompatibility.fullBoundaryMass_eq_boundaryMass
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.compact_rational_all_numberFields_noether_closure
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.compact_rational_varying_numberFields_ratio_limit

#print axioms ArithCoh.Parshin.PrymFixedModelRealization.Basepoints.frozen_basepoint_parameters
#print axioms ArithCoh.Parshin.PrymFixedModelRealization.Basepoints.normalizedBasepoints_card
