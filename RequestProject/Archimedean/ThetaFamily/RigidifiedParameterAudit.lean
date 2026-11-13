import RequestProject.Archimedean.ThetaFamily.RigidifiedLineGroupoid
import RequestProject.Archimedean.ThetaFamily.OrderedRigidifiedFamily
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
open ArithCoh.Archimedean.ThetaFamily
#print axioms originalPullbackUnitIso_comp
#print axioms RigidifiedIso.refl
#print axioms RigidifiedIso.trans
#print axioms RigidifiedIso.symm
#print axioms normalizedPair
#print axioms sectionPullbackSquare
#print axioms pullbackRigidifiedLine
#print axioms pullbackRigidifiedIso
#print axioms parameterSection
#print axioms parameterSection_fst
#print axioms parameterSection_snd
#print axioms normalizedParameterPullback
#print axioms pullbackComposition_assoc
#print axioms pullbackComposition_id_left
#print axioms pullbackComposition_id_right
#print axioms pullbackCongr_trans
#print axioms pullbackComposition_congr_left
#print axioms pullbackComposition_congr_right
#print axioms pullbackComposition_assoc_inv
#print axioms pullbackUnit_identity
#print axioms pullbackComposition_assoc_inv_right
#print axioms sectionPullbackSquare_comp
#print axioms sectionPullbackSquare_id
#print axioms pullbackRigidifiedLine_identity
#print axioms pullbackRigidifiedLine_composition
#check @pullbackRigidifiedIso
#check @normalizedParameterPullback
#check @sectionPullbackSquare_comp
#check @sectionPullbackSquare_id
#check @pullbackRigidifiedLine_identity
#check @pullbackRigidifiedLine_composition
#print pullbackRigidifiedLine
#print normalizedParameterPullback
#print RigidifiedIso

#print axioms RigidifiedIso.ext
#print axioms rigidifiedLineGroupoid
#print axioms rigidifiedPullbackFunctor
#print axioms rigidifiedPullbackFunctor_identity
#print axioms rigidifiedPullbackFunctor_composition
#check @rigidifiedLineGroupoid
#check @rigidifiedPullbackFunctor
#check @rigidifiedPullbackFunctor_identity
#check @rigidifiedPullbackFunctor_composition
#print rigidifiedPullbackFunctor
