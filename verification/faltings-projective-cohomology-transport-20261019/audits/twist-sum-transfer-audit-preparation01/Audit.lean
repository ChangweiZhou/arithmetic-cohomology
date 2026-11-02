import RequestProject.PNCohomology.CohomologyIsoCore
import RequestProject.TwistGeneration.FiniteTwistSumsCore
import RequestProject.ProjectiveFiniteness.TwistCohomologyFiniteCore

noncomputable def TwistSumTransferAudit.restrictPresentationFinite (R : Type) [CommRing R] (N : Nat) {A : Type} [Finite A] (n : A → Int) (i : Fin (N + 1)) : (ArithCoh.TwistGeneration.twistSumRestrictPresentation R N n i).IsFinite := inferInstance
noncomputable def TwistSumTransferAudit.quasicoherentDataFinitePresentation (R : Type) [CommRing R] (N : Nat) {A : Type} [Finite A] (n : A → Int) : (ArithCoh.TwistGeneration.twistSumQuasicoherentData R N n).IsFinitePresentation := inferInstance

set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true
set_option pp.fullNames true

#check @ArithCoh.PNCoh.toSheaf_map_baseAct_comm
#print axioms ArithCoh.PNCoh.toSheaf_map_baseAct_comm
#check @ArithCoh.PNCoh.HR_linearEquiv_of_iso
#print axioms ArithCoh.PNCoh.HR_linearEquiv_of_iso
#check @finiteTwistSumsHasWeakSheafify
#print axioms finiteTwistSumsHasWeakSheafify
#check @finiteTwistSumsHasWeakSheafifyOver
#print axioms finiteTwistSumsHasWeakSheafifyOver
#check @finiteTwistSumsWEqualsLocallyBijectiveOver
#print axioms finiteTwistSumsWEqualsLocallyBijectiveOver
#check @ArithCoh.TwistGeneration.twistSum
#print axioms ArithCoh.TwistGeneration.twistSum
#check @ArithCoh.TwistGeneration.twistSumι
#print axioms ArithCoh.TwistGeneration.twistSumι
#check @ArithCoh.TwistGeneration.twistSumDesc
#print axioms ArithCoh.TwistGeneration.twistSumDesc
#check @ArithCoh.TwistGeneration.twistSumι_desc
#print axioms ArithCoh.TwistGeneration.twistSumι_desc
#check @ArithCoh.TwistGeneration.twistSumDesc_app_ι
#print axioms ArithCoh.TwistGeneration.twistSumDesc_app_ι
#check @ArithCoh.TwistGeneration.twistSumFrame
#print axioms ArithCoh.TwistGeneration.twistSumFrame
#check @ArithCoh.TwistGeneration.twistSumDesc_app_frame
#print axioms ArithCoh.TwistGeneration.twistSumDesc_app_frame
#check @ArithCoh.TwistGeneration.twistSumRestrictIso
#print axioms ArithCoh.TwistGeneration.twistSumRestrictIso
#check @ArithCoh.TwistGeneration.twistSumRestrictPresentation
#print axioms ArithCoh.TwistGeneration.twistSumRestrictPresentation
#check @ArithCoh.TwistGeneration.twistSumQuasicoherentData
#print axioms ArithCoh.TwistGeneration.twistSumQuasicoherentData
#check @ArithCoh.TwistGeneration.twistSum_isQuasicoherent
#print axioms ArithCoh.TwistGeneration.twistSum_isQuasicoherent
#check @ArithCoh.TwistGeneration.twistSum_isFinitePresentation
#print axioms ArithCoh.TwistGeneration.twistSum_isFinitePresentation
#check @TwistSumTransferAudit.restrictPresentationFinite
#print axioms TwistSumTransferAudit.restrictPresentationFinite
#check @TwistSumTransferAudit.quasicoherentDataFinitePresentation
#print axioms TwistSumTransferAudit.quasicoherentDataFinitePresentation
#check @ArithCoh.TwistGeneration.twistSumι_desc_assoc
#print axioms ArithCoh.TwistGeneration.twistSumι_desc_assoc
#check @ArithCoh.SheafCoh.H'map_sum
#print axioms ArithCoh.SheafCoh.H'map_sum
#check @twistCohomologyHasFiniteBiproducts
#print axioms twistCohomologyHasFiniteBiproducts
#check @ArithCoh.ProjectiveFiniteness.biproduct_cohomology_finite
#print axioms ArithCoh.ProjectiveFiniteness.biproduct_cohomology_finite
#check @ArithCoh.ProjectiveFiniteness.twistSum_cohomology_finite
#print axioms ArithCoh.ProjectiveFiniteness.twistSum_cohomology_finite
