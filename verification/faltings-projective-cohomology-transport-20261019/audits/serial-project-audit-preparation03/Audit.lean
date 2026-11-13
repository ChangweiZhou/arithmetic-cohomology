import RequestProject.PNCohomology.AffineInjectiveQuotientCore
import RequestProject.PNCohomology.AffineDerivedAcyclicCore
import RequestProject.ProjectiveFiniteness.AffineQuasicoherentAcyclicCore
import RequestProject.PNCohomology.StandardCechCoverCore
import RequestProject.PNCohomology.StandardAffineIntersectionsCore
import RequestProject.ProjectiveFiniteness.StandardIntersectionAcyclicCore
import RequestProject.PNCohomology.CechFreeResolutionCore
import RequestProject.PNCohomology.ExtResolutionStagesCore

set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true
set_option pp.fullNames true

#check @ArithCoh.AffineAcyclic.basicAcyclic_quotient
#print axioms ArithCoh.AffineAcyclic.basicAcyclic_quotient
#check @ArithCoh.AffineAcyclic.Hq_subsingleton_of_basicAcyclic
#print axioms ArithCoh.AffineAcyclic.Hq_subsingleton_of_basicAcyclic
#check @ArithCoh.AffineAcyclic.affine_Hq_subsingleton_of_localizesOn
#print axioms ArithCoh.AffineAcyclic.affine_Hq_subsingleton_of_localizesOn
#check @ArithCoh.ProjectiveFiniteness.affineQuasicoherentEnoughInjectives
#print axioms ArithCoh.ProjectiveFiniteness.affineQuasicoherentEnoughInjectives
#check @ArithCoh.ProjectiveFiniteness.affine_Hq_subsingleton_of_isQuasicoherent
#print axioms ArithCoh.ProjectiveFiniteness.affine_Hq_subsingleton_of_isQuasicoherent
#check @ArithCoh.Projective.stdOpen
#print axioms ArithCoh.Projective.stdOpen
#check @ArithCoh.Projective.iSup_stdOpen
#print axioms ArithCoh.Projective.iSup_stdOpen
#check @ArithCoh.PNCoh.stdInter
#print axioms ArithCoh.PNCoh.stdInter
#check @ArithCoh.PNCoh.pnSys
#print axioms ArithCoh.PNCoh.pnSys
#check @ArithCoh.PNCoh.pnSys_O
#print axioms ArithCoh.PNCoh.pnSys_O
#check @ArithCoh.PNCoh.pnSys_empty
#print axioms ArithCoh.PNCoh.pnSys_empty
#check @ArithCoh.PNCoh.pnSys_cov
#print axioms ArithCoh.PNCoh.pnSys_cov
#check @ArithCoh.PNCoh.pnStruct
#print axioms ArithCoh.PNCoh.pnStruct
#check @ArithCoh.PNCoh.pnBase
#print axioms ArithCoh.PNCoh.pnBase
#check @ArithCoh.Projective.Xn
#print axioms ArithCoh.Projective.Xn
#check @ArithCoh.Projective.Xn_mem
#print axioms ArithCoh.Projective.Xn_mem
#check @ArithCoh.PNCoh.Xprod
#print axioms ArithCoh.PNCoh.Xprod
#check @ArithCoh.PNCoh.Xprod_mem
#print axioms ArithCoh.PNCoh.Xprod_mem
#check @ArithCoh.PNCoh.stdInter_eq_basicOpen
#print axioms ArithCoh.PNCoh.stdInter_eq_basicOpen
#check @ArithCoh.PNCoh.isAffineOpen_stdInter
#print axioms ArithCoh.PNCoh.isAffineOpen_stdInter
#check @ArithCoh.ProjectiveFiniteness.projective_Hq_stdInter_subsingleton
#print axioms ArithCoh.ProjectiveFiniteness.projective_Hq_stdInter_subsingleton
#check @ArithCoh.ProjectiveFiniteness.projective_acyclic
#print axioms ArithCoh.ProjectiveFiniteness.projective_acyclic
#check @ArithCoh.CechRes.Sh
#print axioms ArithCoh.CechRes.Sh
#check @ArithCoh.CechRes.fy
#print axioms ArithCoh.CechRes.fy
#check @ArithCoh.CechRes.fyMap
#print axioms ArithCoh.CechRes.fyMap
#check @ArithCoh.CechRes.sec
#print axioms ArithCoh.CechRes.sec
#check @ArithCoh.CechRes.sec_apply
#print axioms ArithCoh.CechRes.sec_apply
#check @ArithCoh.CechRes.sec_fyMap
#print axioms ArithCoh.CechRes.sec_fyMap
#check @ArithCoh.CechRes.sec_comp
#print axioms ArithCoh.CechRes.sec_comp
#check @ArithCoh.CechRes.Idx
#print axioms ArithCoh.CechRes.Idx
#check @ArithCoh.CechRes.summand
#print axioms ArithCoh.CechRes.summand
#check @ArithCoh.CechRes.K
#print axioms ArithCoh.CechRes.K
#check @ArithCoh.CechRes.card_erase_idx
#print axioms ArithCoh.CechRes.card_erase_idx
#check @ArithCoh.CechRes.dK
#print axioms ArithCoh.CechRes.dK
#check @ArithCoh.CechRes.toCoch
#print axioms ArithCoh.CechRes.toCoch
#check @ArithCoh.CechRes.toCoch_pos
#print axioms ArithCoh.CechRes.toCoch_pos
#check @ArithCoh.CechRes.toCoch_conc
#print axioms ArithCoh.CechRes.toCoch_conc
#check @ArithCoh.CechRes.toCoch_add
#print axioms ArithCoh.CechRes.toCoch_add
#check @ArithCoh.CechRes.toCoch_comp
#print axioms ArithCoh.CechRes.toCoch_comp
#check @ArithCoh.CechRes.toCoch_injective
#print axioms ArithCoh.CechRes.toCoch_injective
#check @ArithCoh.CechRes.toCoch_surjective
#print axioms ArithCoh.CechRes.toCoch_surjective
#check @ArithCoh.CechRes.toCoch_d
#print axioms ArithCoh.CechRes.toCoch_d
#check @ArithCoh.CechRes.dK_dK
#print axioms ArithCoh.CechRes.dK_dK
#check @ArithCoh.ExtRes.stage
#print axioms ArithCoh.ExtRes.stage
#check @ArithCoh.ExtRes.Z
#print axioms ArithCoh.ExtRes.Z
#check @ArithCoh.ExtRes.π
#print axioms ArithCoh.ExtRes.π
#check @ArithCoh.ExtRes.ι
#print axioms ArithCoh.ExtRes.ι
#check @ArithCoh.ExtRes.d_π
#print axioms ArithCoh.ExtRes.d_π
#check @ArithCoh.ExtRes.π_zero
#print axioms ArithCoh.ExtRes.π_zero
#check @ArithCoh.ExtRes.π_ι
#print axioms ArithCoh.ExtRes.π_ι
#check @ArithCoh.ExtRes.ι_π
#print axioms ArithCoh.ExtRes.ι_π
#check @ArithCoh.ExtRes.ι_d
#print axioms ArithCoh.ExtRes.ι_d
#check @ArithCoh.ExtRes.S
#print axioms ArithCoh.ExtRes.S
#check @ArithCoh.ExtRes.epi_π
#print axioms ArithCoh.ExtRes.epi_π
#check @ArithCoh.ExtRes.S_shortExact
#print axioms ArithCoh.ExtRes.S_shortExact
