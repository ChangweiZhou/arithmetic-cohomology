import RequestProject.Parshin.PrymTripleConfirmed

/-! Dependency receipts for the currently built isolated-triple modules. -/

-- BlockCokernel.lean
#print axioms ArithCoh.Parshin.PrymTriple.block
#print axioms ArithCoh.Parshin.PrymTriple.schur
#print axioms ArithCoh.Parshin.PrymTriple.schurLinear
#print axioms ArithCoh.Parshin.PrymTriple.block_even
#print axioms ArithCoh.Parshin.PrymTriple.block_odd
#print axioms ArithCoh.Parshin.PrymTriple.schur_image
#print axioms ArithCoh.Parshin.PrymTriple.block_image_iff
#print axioms ArithCoh.Parshin.PrymTriple.schurQuotient
#print axioms ArithCoh.Parshin.PrymTriple.schurQuotient_surjective
#print axioms ArithCoh.Parshin.PrymTriple.block_range_kernel
#print axioms ArithCoh.Parshin.PrymTriple.blockCokernelEquiv
#print axioms ArithCoh.Parshin.PrymTriple.block_determinant
#print axioms ArithCoh.Parshin.PrymTriple.pivotMatrix
#print axioms ArithCoh.Parshin.PrymTriple.pivotA
#print axioms ArithCoh.Parshin.PrymTriple.pivotB
#print axioms ArithCoh.Parshin.PrymTriple.pivotC
#print axioms ArithCoh.Parshin.PrymTriple.pivotD
#print axioms ArithCoh.Parshin.PrymTriple.pivot_blocks
#print axioms ArithCoh.Parshin.PrymTriple.reindexCokernelEquiv
#print axioms ArithCoh.Parshin.PrymTriple.pivotCokernelEquiv
#print axioms ArithCoh.Parshin.PrymTriple.span_eq_of_order_eq
#print axioms ArithCoh.Parshin.PrymTriple.pivot_schur_order
#print axioms ArithCoh.Parshin.PrymTriple.pivotPowerCokernelEquiv

-- Canonical.lean
#print axioms ArithCoh.Parshin.PrymTriple.canonicalRestrictions
#print axioms ArithCoh.Parshin.PrymTriple.factorRestrictions
#print axioms ArithCoh.Parshin.PrymTriple.unit_frame_from_restrictions
#print axioms ArithCoh.Parshin.PrymTriple.canonical_basis_from_restrictions
#print axioms ArithCoh.Parshin.PrymTriple.factor_basis_from_restrictions

-- Charts.lean
#print axioms ArithCoh.Parshin.PrymTriple.inner_branch_product
#print axioms ArithCoh.Parshin.PrymTriple.inner_cover_equation
#print axioms ArithCoh.Parshin.PrymTriple.outer_normalization_equation
#print axioms ArithCoh.Parshin.PrymTriple.outside_constant_unit
#print axioms ArithCoh.Parshin.PrymTriple.pairSymmetricFrame
#print axioms ArithCoh.Parshin.PrymTriple.fourSymmetricFrame
#print axioms ArithCoh.Parshin.PrymTriple.pair_symmetric_determinant
#print axioms ArithCoh.Parshin.PrymTriple.four_symmetric_determinant
#print axioms ArithCoh.Parshin.PrymTriple.separatingIncidence
#print axioms ArithCoh.Parshin.PrymTriple.separating_cycle_kernel
#print axioms ArithCoh.Parshin.PrymTriple.coveringIncidence
#print axioms ArithCoh.Parshin.PrymTriple.coveringCycleEquiv

-- EvenOdd.lean
#print axioms ArithCoh.Parshin.PrymTriple.evenMinor
#print axioms ArithCoh.Parshin.PrymTriple.oddFunctional
#print axioms ArithCoh.Parshin.PrymTriple.even_odd_image
#print axioms ArithCoh.Parshin.PrymTriple.oddFunctional_surjective
#print axioms ArithCoh.Parshin.PrymTriple.evenOddCokernelEquiv
#print axioms ArithCoh.Parshin.PrymTriple.even_odd_fitting

-- Examples.lean
#print axioms ArithCoh.Parshin.PrymTriple.firstSelection
#print axioms ArithCoh.Parshin.PrymTriple.repairSelection
#print axioms ArithCoh.Parshin.PrymTriple.thirdLabels
#print axioms ArithCoh.Parshin.PrymTriple.thirdSelection
#print axioms ArithCoh.Parshin.PrymTriple.firstStable
#print axioms ArithCoh.Parshin.PrymTriple.repairStable
#print axioms ArithCoh.Parshin.PrymTriple.thirdStable
#print axioms ArithCoh.Parshin.PrymTriple.orderedQuartic_enumeration
#print axioms ArithCoh.Parshin.PrymTriple.first_raw
#print axioms ArithCoh.Parshin.PrymTriple.repair_raw
#print axioms ArithCoh.Parshin.PrymTriple.third_raw
#print axioms ArithCoh.Parshin.PrymTriple.first_weights
#print axioms ArithCoh.Parshin.PrymTriple.repair_weights
#print axioms ArithCoh.Parshin.PrymTriple.third_weights
#print axioms ArithCoh.Parshin.PrymTriple.firstUnit
#print axioms ArithCoh.Parshin.PrymTriple.repairUnit
#print axioms ArithCoh.Parshin.PrymTriple.first_determinant
#print axioms ArithCoh.Parshin.PrymTriple.repair_stable_determinant
#print axioms ArithCoh.Parshin.PrymTriple.third_determinant
#print axioms ArithCoh.Parshin.PrymTriple.firstUnit_isUnit
#print axioms ArithCoh.Parshin.PrymTriple.repairUnit_isUnit
#print axioms ArithCoh.Parshin.PrymTriple.repair_stable_bijective
#print axioms ArithCoh.Parshin.PrymTriple.full_stable_surjective
#print axioms ArithCoh.Parshin.PrymTriple.third_raw_isUnit
#print axioms ArithCoh.Parshin.PrymTriple.first_order
#print axioms ArithCoh.Parshin.PrymTriple.third_order
#print axioms ArithCoh.Parshin.PrymTriple.first_raw_order
#print axioms ArithCoh.Parshin.PrymTriple.repair_raw_order

-- Fixed.lean
#print axioms ArithCoh.Parshin.PrymTriple.fixedSelection
#print axioms ArithCoh.Parshin.PrymTriple.fixedEvenSelection
#print axioms ArithCoh.Parshin.PrymTriple.fixedStable
#print axioms ArithCoh.Parshin.PrymTriple.fixedEvenFormula
#print axioms ArithCoh.Parshin.PrymTriple.fixed_even_formula
#print axioms ArithCoh.Parshin.PrymTriple.fixed_even_zero_determinant
#print axioms ArithCoh.Parshin.PrymTriple.fixed_even_map
#print axioms ArithCoh.Parshin.PrymTriple.fixed_weights
#print axioms ArithCoh.Parshin.PrymTriple.fixed_odd_row
#print axioms ArithCoh.Parshin.PrymTriple.fixed_odd_column
#print axioms ArithCoh.Parshin.PrymTriple.fixed_even_unit
#print axioms ArithCoh.Parshin.PrymTriple.fixedCokernelEquiv
#print axioms ArithCoh.Parshin.PrymTriple.fixed_fitting
#print axioms ArithCoh.Parshin.PrymTriple.fixed_length
#print axioms ArithCoh.Parshin.PrymTriple.repairedSelection
#print axioms ArithCoh.Parshin.PrymTriple.repairedStable
#print axioms ArithCoh.Parshin.PrymTriple.repairedEvenSelection
#print axioms ArithCoh.Parshin.PrymTriple.repaired_even
#print axioms ArithCoh.Parshin.PrymTriple.repaired_even_odd_zero
#print axioms ArithCoh.Parshin.PrymTriple.repaired_odd_column
#print axioms ArithCoh.Parshin.PrymTriple.repaired_surjective
#print axioms ArithCoh.Parshin.PrymTriple.fixedRaw
#print axioms ArithCoh.Parshin.PrymTriple.fixedRawSelection
#print axioms ArithCoh.Parshin.PrymTriple.fixed_raw_coprime
#print axioms ArithCoh.Parshin.PrymTriple.fixed_raw_surjective

-- GoodPairs.lean
#print axioms ArithCoh.Parshin.PrymTriple.exists_label_frame
#print axioms ArithCoh.Parshin.PrymTriple.labelFrame
#print axioms ArithCoh.Parshin.PrymTriple.labelFrame_spec
#print axioms ArithCoh.Parshin.PrymTriple.labelFrame_complement
#print axioms ArithCoh.Parshin.PrymTriple.labelFrame_support
#print axioms ArithCoh.Parshin.PrymTriple.sortedPair
#print axioms ArithCoh.Parshin.PrymTriple.sortedPair_set
#print axioms ArithCoh.Parshin.PrymTriple.sortedPair_column
#print axioms ArithCoh.Parshin.PrymTriple.goodSelection
#print axioms ArithCoh.Parshin.PrymTriple.good_raw_matrix
#print axioms ArithCoh.Parshin.PrymTriple.good_weights

-- Grade.lean
#print axioms ArithCoh.Parshin.PrymTriple.good_stable_order_of_grade_nonnegative

-- Ideals.lean
#print axioms ArithCoh.Parshin.PrymTriple.fitting_top_of_surjective
#print axioms ArithCoh.Parshin.PrymTriple.fixed_not_surjective
#print axioms ArithCoh.Parshin.PrymTriple.repaired_fitting
#print axioms ArithCoh.Parshin.PrymTriple.full_repair_fitting

-- ModelAlgebra.lean
#print axioms ArithCoh.Parshin.PrymTriple.matching
#print axioms ArithCoh.Parshin.PrymTriple.glued
#print axioms ArithCoh.Parshin.PrymTriple.glue
#print axioms ArithCoh.Parshin.PrymTriple.gluingEquiv
#print axioms ArithCoh.Parshin.PrymTriple.unit_basis_from_component_restrictions
#print axioms ArithCoh.Parshin.PrymTriple.bicanonicalNode
#print axioms ArithCoh.Parshin.PrymTriple.canonicalNode
#print axioms ArithCoh.Parshin.PrymTriple.node_leading_unit
#print axioms ArithCoh.Parshin.PrymTriple.bicanonical_node_identity
#print axioms ArithCoh.Parshin.PrymTriple.canonical_node_identity
#print axioms ArithCoh.Parshin.PrymTriple.covering_node_identity
#print axioms ArithCoh.Parshin.PrymTriple.elliptic_collision_thickness
#print axioms ArithCoh.Parshin.PrymTriple.saturated
#print axioms ArithCoh.Parshin.PrymTriple.full_rank_saturation
#print axioms ArithCoh.Parshin.PrymTriple.full_rank_minor_saturation

-- Pivots.lean
#print axioms ArithCoh.Parshin.PrymTriple.rowFirst
#print axioms ArithCoh.Parshin.PrymTriple.colFirst
#print axioms ArithCoh.Parshin.PrymTriple.rowThird
#print axioms ArithCoh.Parshin.PrymTriple.colThird
#print axioms ArithCoh.Parshin.PrymTriple.firstPivot
#print axioms ArithCoh.Parshin.PrymTriple.first_pivot_raw
#print axioms ArithCoh.Parshin.PrymTriple.first_pivot_zero_det
#print axioms ArithCoh.Parshin.PrymTriple.branches_map
#print axioms ArithCoh.Parshin.PrymTriple.first_pivot_unit
#print axioms ArithCoh.Parshin.PrymTriple.first_pivot_reindex
#print axioms ArithCoh.Parshin.PrymTriple.thirdNormalized
#print axioms ArithCoh.Parshin.PrymTriple.third_frame
#print axioms ArithCoh.Parshin.PrymTriple.third_weights_pointwise
#print axioms ArithCoh.Parshin.PrymTriple.third_normalized
#print axioms ArithCoh.Parshin.PrymTriple.thirdPivot
#print axioms ArithCoh.Parshin.PrymTriple.third_pivot_zero_det
#print axioms ArithCoh.Parshin.PrymTriple.thirdNormalized_map
#print axioms ArithCoh.Parshin.PrymTriple.third_pivot_unit
#print axioms ArithCoh.Parshin.PrymTriple.third_pivot_reindex
#print axioms ArithCoh.Parshin.PrymTriple.firstCokernelEquiv
#print axioms ArithCoh.Parshin.PrymTriple.thirdCokernelEquiv
#print axioms ArithCoh.Parshin.PrymTriple.first_length
#print axioms ArithCoh.Parshin.PrymTriple.third_length

-- PolynomialColumns.lean
#print axioms ArithCoh.Parshin.PrymTriple.quartic_expansion
#print axioms ArithCoh.Parshin.PrymTriple.quartic_product_coeff
#print axioms ArithCoh.Parshin.PrymTriple.orderedQuartic_coeff
#print axioms ArithCoh.Parshin.PrymTriple.branchForm_relabel
#print axioms ArithCoh.Parshin.PrymTriple.orderedQuartic_frame
#print axioms ArithCoh.Parshin.PrymTriple.orderedQuartic_frame_complement
#print axioms ArithCoh.Parshin.PrymTriple.branchMatrix_map

-- Raw.lean
#print axioms ArithCoh.Parshin.PrymTriple.every_triple_raw_surjective

-- Regime.lean
#print axioms ArithCoh.Parshin.PrymTriple.Separated
#print axioms ArithCoh.Parshin.PrymTriple.scaled_sub_unit
#print axioms ArithCoh.Parshin.PrymTriple.outside_scaled_sub_unit
#print axioms ArithCoh.Parshin.PrymTriple.branch_difference_order
#print axioms ArithCoh.Parshin.PrymTriple.internal_ordered_count
#print axioms ArithCoh.Parshin.PrymTriple.branch_discriminant_order
#print axioms ArithCoh.Parshin.PrymTriple.stableFinMatrix
#print axioms ArithCoh.Parshin.PrymTriple.weighted_minimum

-- Repair.lean
#print axioms ArithCoh.Parshin.PrymTriple.fullRepairSelection
#print axioms ArithCoh.Parshin.PrymTriple.fullRepairStable
#print axioms ArithCoh.Parshin.PrymTriple.repairEmbedding
#print axioms ArithCoh.Parshin.PrymTriple.repair_submatrix
#print axioms ArithCoh.Parshin.PrymTriple.full_repair_surjective

-- SourceFrames.lean
#print axioms ArithCoh.Parshin.PrymTriple.pairHodgeFrame
#print axioms ArithCoh.Parshin.PrymTriple.fourHodgeFrame
#print axioms ArithCoh.Parshin.PrymTriple.pair_symmetric_weights
#print axioms ArithCoh.Parshin.PrymTriple.four_symmetric_weights
#print axioms ArithCoh.Parshin.PrymTriple.pair_hodge_determinant
#print axioms ArithCoh.Parshin.PrymTriple.four_hodge_determinant

-- Stable.lean
#print axioms ArithCoh.Parshin.PrymTriple.branches
#print axioms ArithCoh.Parshin.PrymTriple.product_branches
#print axioms ArithCoh.Parshin.PrymTriple.orderedQuartic_constant
#print axioms ArithCoh.Parshin.PrymTriple.raw_constant
#print axioms ArithCoh.Parshin.PrymTriple.stableColumn
#print axioms ArithCoh.Parshin.PrymTriple.stablePacket
#print axioms ArithCoh.Parshin.PrymTriple.targetFrame
#print axioms ArithCoh.Parshin.PrymTriple.integral_frame_identity
#print axioms ArithCoh.Parshin.PrymTriple.target_determinant
#print axioms ArithCoh.Parshin.PrymTriple.stable_minor_identity
#print axioms ArithCoh.Parshin.PrymTriple.stable_minor_order

-- SupportOrders.lean
#print axioms ArithCoh.Parshin.PrymTriple.edge_order
#print axioms ArithCoh.Parshin.PrymTriple.good_raw_order

-- Target.lean
#print axioms ArithCoh.Parshin.PrymTriple.targetFunctional
#print axioms ArithCoh.Parshin.PrymTriple.target_image_iff
#print axioms ArithCoh.Parshin.PrymTriple.target_kernel
#print axioms ArithCoh.Parshin.PrymTriple.targetFunctional_surjective
#print axioms ArithCoh.Parshin.PrymTriple.targetCokernelEquiv
#print axioms ArithCoh.Parshin.PrymTriple.target_colength

-- Weights.lean
#print axioms ArithCoh.Parshin.PrymTriple.triples
#print axioms ArithCoh.Parshin.PrymTriple.originalCluster
#print axioms ArithCoh.Parshin.PrymTriple.failureCluster
#print axioms ArithCoh.Parshin.PrymTriple.hit
#print axioms ArithCoh.Parshin.PrymTriple.pairWeight
#print axioms ArithCoh.Parshin.PrymTriple.fourWeight
#print axioms ArithCoh.Parshin.PrymTriple.weight
#print axioms ArithCoh.Parshin.PrymTriple.constantSupport
#print axioms ArithCoh.Parshin.PrymTriple.hodgeChanges
#print axioms ArithCoh.Parshin.PrymTriple.internalEdges
#print axioms ArithCoh.Parshin.PrymTriple.grade
#print axioms ArithCoh.Parshin.PrymTriple.triple_count
#print axioms ArithCoh.Parshin.PrymTriple.hit_complement
#print axioms ArithCoh.Parshin.PrymTriple.constant_exponent
#print axioms ArithCoh.Parshin.PrymTriple.pair_weights_sum
#print axioms ArithCoh.Parshin.PrymTriple.four_weights_sum
