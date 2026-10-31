import RequestProject.Deligne.FRR.ZDualP1Mod
import RequestProject.Deligne.FRR.ZDualTrace
import RequestProject.Deligne.FRR.ZDualLatticeTrace

/-! Axiom audit for Z15L: Serre duality for every lattice bundle `O(D)` on a two-chart curve finite over
`ℙ¹_k` (any field `k`), the trace-dual description of the dual side, and the twist `(I·M)ᵛ = I⁻¹·Mᵛ`
(row Z15 `hdual`, worker wF1). -/

open ArithCoh.Deligne.FRR

#print axioms zdEv
#print axioms zdEv_eval
#print axioms zdS0_apply
#print axioms zdS1_apply
#print axioms zdS0_unique
#print axioms zdS1_unique
#print axioms zd_span_r1
#print axioms zd_cech_iso
#print axioms zd_dual_cech_iso
#print axioms zd_finrank_h1_eq_h0_dual
#print axioms zd_finrank_h0_eq_h1_dual
#print axioms zd_traceDual_mul
#print axioms zdTrHom_spec
#print axioms zdTrHom_bijective
#print axioms zdTrEquiv_spec
#print axioms zdφ01_toLaurent
#print axioms zdφ01_invert
#print axioms zdφ0_injective
#print axioms zdφ1_injective
#print axioms zdφ01_injective
#print axioms zdC_injective
#print axioms zdLatEquiv
#print axioms zdC1_eq
#print axioms zd_lat_isQIso
#print axioms zd_b0_eq
#print axioms zd_dual_transition
#print axioms zd_lattice_h1_eq_h0_dual
#print axioms zd_lattice_h0_eq_h1_dual
#print axioms zd_mem_lat_traceDual_iff
#print axioms zd_mem_lat_dual1_iff
