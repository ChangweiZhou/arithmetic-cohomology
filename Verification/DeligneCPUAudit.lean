import RequestProject.Deligne.FRR.CPUPoint

/-! Axiom audit for M5b-CPU (worker wF3): unramifiedness of a base change at a field-valued point —
the commutative-algebra core (`CPUKernel`, `CPUCore`, `CPUAlgebraic`), the fibre-dimension and stalk
inputs (`CPUChain`, `CPUStalk`, `CPUPointEval`, `CPUPointSetup`) and the general scheme statement
`frrCPU_point_uniformizer` (`CPUPoint`), FRR's `ArakelovComplexPointUniformizer` in general form. -/

open ArithCoh.Deligne.FRR

#print axioms frrCPU_ker_eq_span
#print axioms frrCPU_ker_localization
#print axioms frrCPU_simpleRoot_factor
#print axioms frrCPU_generator_mem
#print axioms frrCPU_adjoin_image_eq_top
#print axioms frrCPU_exists_common_denominator
#print axioms frrCPU_ker_away_eq_span
#print axioms frrCPU_adjoin_range_denominators
#print axioms frrCPU_isIntegral_of_maximal
#print axioms frrCPU_exists_simpleRoot_poly
#print axioms frrCPU_two_le_topologicalKrullDim
#print axioms frrCPU_fibre_prime_eq
#print axioms frrCPU_local_generation
#print axioms frrCPU_mem_maximalIdeal_iff
#print axioms frrCPU_primeIdealOf_eq_ker
#print axioms frrCPU_stalkClosedPointTo_germ
#print axioms frrCPU_map_injective_of_eq
#print axioms frrCPU_quasiCompact_of_field
#print axioms frrCPUBaseMap_spec
#print axioms frrCPUBaseMap_finiteType
#print axioms frrCPU_square_sections
#print axioms frrCPU_point_scalar
#print axioms frrCPU_point_uniformizer
