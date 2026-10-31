import RequestProject.Deligne.FRR.R08Jacobian
import RequestProject.Deligne.FRR.R08PiCovolume
import RequestProject.Deligne.FRR.R08SteinitzFrame
import RequestProject.Deligne.FRR.R08DetIdeal
import RequestProject.Deligne.FRR.R08Covolume
import RequestProject.Deligne.FRR.R08Coordinates
import RequestProject.Deligne.FRR.R08HaarChi
import RequestProject.Deligne.FRR.R08RealPlace

/-! Axiom audit for R08 / X01 (worker wF2): covolume of the H⁰ lattice, `N(det M)·|d_K|^{r/2}`,
FRR's Haar χ in covolume and Arakelov-degree form, and the real-place obstruction.
Consumer patch `docs/consumer_patches/FaltingsR08CovolumeChi.lean`
(mock check `Verification/DeligneR08AdapterMock.lean`). -/

open ArithCoh.Deligne.FRR

#print axioms frrR08_covolume_smul
#print axioms frrR08_covolume_comap_symm
#print axioms frrR08MatrixMap_det
#print axioms frrR08_covolume_pi
#print axioms frrR08_exists_steinitzFrame
#print axioms frrR08DetSpan_eq_of_frame
#print axioms frrR08DetIdeal_absNorm_of_frame
#print axioms frrR08Lattice_eq_comap
#print axioms frrR08Lattice_discrete
#print axioms frrR08Lattice_isZLattice
#print axioms frrR08_covolume_eq_absNorm_detIdeal
#print axioms frrR08CoordMap_range
#print axioms frrR08CoordImage_span
#print axioms frrR08_tensor_subsingleton_of_isTorsion
#print axioms frrR08_rank_eq_zero_of_isTorsion
#print axioms frrR08_card_torsion_of_isTorsion
#print axioms frrR08_covolume_rank_zero
#print axioms frrR08BaseCovolume_eq
#print axioms frrR08_isTorsion_of_finite
#print axioms frrR08_torsion_finite
#print axioms frrR08_covolume_coordMap
#print axioms frrR08_absNorm_detIdeal_pos
#print axioms frrR08HaarChiExpr_eq_detDegree
#print axioms frrR08_covolume_eq_exp_haarChiExpr
#print axioms frrR08_finrank_euclidean_lattice
#print axioms frrR08_finrank_lattice
#print axioms frrR08_not_isZLattice_euclidean_of_isReal
