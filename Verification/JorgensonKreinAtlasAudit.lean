import RequestProject.Jorgenson.Gluing.KreinAtlasForm
import RequestProject.Jorgenson.Gluing.KreinAtlasCircle
import RequestProject.Jorgenson.Gluing.KreinHeat

-- B4c, part 1: realified AtlasPort energy form and resolvent identification
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.GraphData.closedForm
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.GraphData.resolvent_one
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.GraphData.resolvent_eigen
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.GraphData.repr_resolvent
#print axioms ArithCoh.Jorgenson.Gluing.Krein.FormData.inner_resolvent_comm
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.atlasGraphData
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.atlasGraphData_weakResolvent
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.atlasClosedForm
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.atlasClosedForm_q_ofSmooth
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.atlasClosedForm_ι_ofSmooth
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.atlasClosedForm_resolvent_one
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.atlas_basis_eigen
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.atlasClosedForm_repr_resolvent
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.atlasClosedForm_repr_resolvent_eq_laplace_heat
-- B4c, part 2: circle boundary space and flat-cylinder trace inequality
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.modeDbarEnergy_eq
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.mul_norm_sq_le_halfLine
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.traceWeight_mul_norm_sq_le
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.cylinderTrace
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.norm_sq_cylinderTrace
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.norm_sq_cylinderTrace_le
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.cylinderTrace_add
#print axioms ArithCoh.Jorgenson.Gluing.KreinAtlas.halfCylinder_extension_energy
-- B4d: trace of a resolvent difference = Laplace transform of θ − θ_D
#print axioms ArithCoh.Jorgenson.Gluing.KreinHeat.SortedEigenbasis.hasSum_inner_apply
#print axioms ArithCoh.Jorgenson.Gluing.KreinHeat.SortedEigenbasis.rearrangement
#print axioms ArithCoh.Jorgenson.Gluing.KreinHeat.SortedEigenbasis.sum_inner_apply_le
#print axioms ArithCoh.Jorgenson.Gluing.KreinHeat.SortedEigenbasis.ev_le_of_inner_le
#print axioms ArithCoh.Jorgenson.Gluing.KreinHeat.tendsto_sum_ev_sub
#print axioms ArithCoh.Jorgenson.Gluing.KreinHeat.hasSum_ev_sub
#print axioms ArithCoh.Jorgenson.Gluing.KreinHeat.trace_sub_eq_laplace
#print axioms ArithCoh.Jorgenson.Gluing.Krein.FormData.inner_dirichletResolvent_le
#print axioms ArithCoh.Jorgenson.Gluing.Krein.ClosedForm.trace_dtnInv_deriv_eq_laplace
#print axioms ArithCoh.Jorgenson.Gluing.KreinHeat.laplace_doubleDifference_eq_sum_trace
