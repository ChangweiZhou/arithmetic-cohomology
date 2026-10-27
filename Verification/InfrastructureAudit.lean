import RequestProject.Infrastructure.DetLine
import RequestProject.Infrastructure.CotangentDet
import RequestProject.Infrastructure.DetLineBC
import RequestProject.Infrastructure.CotangentLocalization
import RequestProject.Infrastructure.CotangentDetMap
import RequestProject.Infrastructure.Hypersurface
import RequestProject.Infrastructure.AdjoinRootPres
import RequestProject.Infrastructure.DetCompute
import RequestProject.Infrastructure.AdjoinRootQuot
import RequestProject.Infrastructure.DetLineBCComp
import RequestProject.Infrastructure.InclAut
import RequestProject.Infrastructure.CotangentNaturality
import RequestProject.Infrastructure.CotangentBaseChange

/-! Axiom audit for `RequestProject/Infrastructure/` (general determinant-line and
cotangent-complex infrastructure). Receipts: `verification/infrastructure/`. -/

open ArithCoh.Infrastructure

#print axioms gen_change
#print axioms eq_smul_gen
#print axioms genBasis
#print axioms Split.det_append
#print axioms Complement.gen_top
#print axioms iota_gen
#print axioms iotaEquiv_gen
#print axioms iota_comp
#print axioms inclComplement
#print axioms inclIso_gen
#print axioms inclIso_trans
#print axioms canonicalIso
#print axioms canonicalIso_eq_via
#print axioms canonicalIso_trans
#print axioms canonicalIso_self
#print axioms cotangent_free_of_incl
-- ring change and localisation
#print axioms ComplementBC.gen_top
#print axioms iotaBC_gen
#print axioms iotaBCEquiv_tmul
#print axioms locComplement
#print axioms locIso
#print axioms locIso_tmul
-- morphisms of presentations
#print axioms inclComplementOf
#print axioms Split.det_append_add
#print axioms C₁
#print axioms canonicalIso_map
-- hypersurface presentations and explicit determinants
#print axioms hypersurfaceBasis
#print axioms adjoinRootPres_ker
#print axioms eqnMv_mem_nonZeroDivisors
#print axioms adjoinRootPresBasis
#print axioms det_two_of
#print axioms det_three_of
#print axioms SplitBC.top_castAdd
#print axioms mk_mem_map_of_iff
#print axioms mk_mem_map_ker_iff
#print axioms of_mem_nonZeroDivisors
-- (C) composition over a change of rings, embedding independence, naturality squares
#print axioms Split.compBC
#print axioms SplitBC.compRight
#print axioms Complement.compBC
#print axioms ComplementBC.compRight
#print axioms Split.top_compBC
#print axioms SplitBC.top_compRight
#print axioms iotaBC_compLeft
#print axioms iotaBC_compRight
#print axioms Complement.map
#print axioms Split.top_map
#print axioms gen_mapBasis_aut
#print axioms inclIso_aut
#print axioms iotaBCEquiv_tmul'
#print axioms locIso_incl
#print axioms swapHom
#print axioms locIso_canonicalIso
#print axioms bcIso_incl
#print axioms jointHom
#print axioms bcIso_canonicalIso
