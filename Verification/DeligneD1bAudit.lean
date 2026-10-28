import RequestProject.Deligne.HermitianCompare
import RequestProject.Deligne.PicClass

/-! Axiom audit for Deligne D1b (§1.1): determinants of two-term perfect complexes over a
general commutative ring, the functorial determinant of quasi-isomorphisms, the comparison with
`FiniteHermitian`, and class-level consequences in `Pic R`. -/

open ArithCoh.Deligne

#print axioms invertible_of_hasRank_one
#print axioms smul_comm_of_rank_one
#print axioms mul_comm_graded
#print axioms wedge_map_indep_right
#print axioms lTE_apply
#print axioms IsQIso.euler
#print axioms conePhi_spec
#print axioms pushQ_spec
#print axioms pushQ_unique
#print axioms pushQ_id
#print axioms conePhi_homotopy
#print axioms pushQ_homotopy
#print axioms pushQ_iso
#print axioms comp_of_cocycle
#print axioms IsQIso.comp
#print axioms conePhi_cocycle
#print axioms detQ_comp
#print axioms detQ_id
#print axioms detQ_homotopy
#print axioms detQ_iso
#print axioms acyclicDet_spec
#print axioms toDetCx_detLineMap
#print axioms acyclicContraction_eq
#print axioms pic_det_exact
#print axioms pic_det_cone
