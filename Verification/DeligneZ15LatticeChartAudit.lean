import RequestProject.Deligne.FRR.ZKLatticeGlue
import RequestProject.Deligne.FRR.ZKTranscendental

/-! Axiom audit for Z15Q: sections of a chart line bundle over an open `W`, `L_{D(x₀)} = ⋃ x₀⁻ⁿ L_W`, nonzero sections
on affines, the chart lattices `I₀`, `I₁` of `O(D)` (finite over `K[x]`, `K[y]`, spanning over `K(x)`) and `hglue`
(row Z15 `hdual`, input (R2), worker wF1). -/

open ArithCoh.Deligne.FRR

#print axioms frrZ_germ_mem_of_cover
#print axioms frrZRatOn
#print axioms mem_frrZRatOn
#print axioms frrZRatOn_mono
#print axioms frrZRatOn_germ_mul
#print axioms frrZRatOn_mul
#print axioms frrZRatOn_one_iff
#print axioms frrZChartOn_germ_cross
#print axioms frrZChartRatOn
#print axioms frrZChartRatOn_mul_eq
#print axioms frrZChartRatOnHom
#print axioms frrZChartRatOnHom_bijective
#print axioms frrZChartRatOnEquiv
#print axioms frrZChartRatOnEquiv_apply
#print axioms frrZChartRatOnEquiv_smul
#print axioms frrZChartRatOnEquiv_res
#print axioms frrZ_germ_basicOpen_clear
#print axioms frrZ_exists_refinement
#print axioms frrZRatOn_of_refinement
#print axioms frrZRatOn_basicOpen_iff
#print axioms frrZRatOn_exists_ne_zero
#print axioms frrZK_span_eq_top
#print axioms frrZKAlgF
#print axioms frrZKAlgF_smul
#print axioms frrZK_lattice_fg
#print axioms frrZK_lat_le_span
#print axioms frrZK_lattice_span_top
#print axioms frrZ_hgt_inv
#print axioms frrZRatOn_congr
#print axioms frrZK_mem_span_ratOn_iff
#print axioms frrZK_span_ratOn_germ_mul
#print axioms frrZK_span_ratOn_bound
#print axioms frrZK_germ_span_le
#print axioms frrZK_span_mono_field
#print axioms frrZK_lattice0
#print axioms frrZKy_eq_inv
#print axioms frrZKUnit_inv_coe
#print axioms frrZK_unit_zpow_smul
#print axioms frrZK_lattice1
#print axioms frrZK_glue_side
#print axioms frrZK_hglue
#print axioms frrZK_transcendental_of_local_hom
#print axioms frrZK_exists_transcendental_of_stalk
