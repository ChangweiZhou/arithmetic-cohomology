import RequestProject.TwistGeneration.TwistSumEpimorphismsCore
import RequestProject.TwistGeneration.FinitePresentationConstruction
import RequestProject.TwistGeneration.AffineKernelPresentations
import RequestProject.TwistGeneration.KernelClosure

set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true
set_option pp.fullNames true
universe u
open CategoryTheory AlgebraicGeometry
namespace TwistPresentationKernelAudit
local instance {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) :
    HasSheafify J AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := J) (D := AddCommGrpCat.{u})
local instance {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) :
    HasWeakSheafify J AddCommGrpCat.{u} := HasSheafify.isRightAdjoint
local instance {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) :
    J.WEqualsLocallyBijective AddCommGrpCat.{u} := inferInstance
local instance {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) :
    J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u}) := inferInstance
theorem presentationOverOfAffineRestrictionFinite {X : Scheme.{u}} (M : X.Modules)
    (U : X.Opens) (hU : IsAffineOpen U)
    (P : SheafOfModules.Presentation.{u} (M.restrict hU.fromSpec)) [P.IsFinite] :
    (ArithCoh.TwistGeneration.presentationOverOfAffineRestriction M U hU P).IsFinite := by
  infer_instance
end TwistPresentationKernelAudit


#check @ArithCoh.TwistGeneration.twistSumDesc_epi_of_span
#print axioms ArithCoh.TwistGeneration.twistSumDesc_epi_of_span
#check @ArithCoh.TwistGeneration.exists_finite_common_twist_generators
#print axioms ArithCoh.TwistGeneration.exists_finite_common_twist_generators
#check @ArithCoh.TwistGeneration.exists_finite_twist_epimorphism
#print axioms ArithCoh.TwistGeneration.exists_finite_twist_epimorphism
#check @ArithCoh.TwistGeneration.FiniteTwistPresentation
#print axioms ArithCoh.TwistGeneration.FiniteTwistPresentation
#check @ArithCoh.TwistGeneration.finiteTwistPresentation
#print axioms ArithCoh.TwistGeneration.finiteTwistPresentation
#check @ArithCoh.TwistGeneration.FiniteTwistPresentation.mk
#print axioms ArithCoh.TwistGeneration.FiniteTwistPresentation.mk
#check @ArithCoh.TwistGeneration.FiniteTwistPresentation.degree
#print axioms ArithCoh.TwistGeneration.FiniteTwistPresentation.degree
#check @ArithCoh.TwistGeneration.FiniteTwistPresentation.rank
#print axioms ArithCoh.TwistGeneration.FiniteTwistPresentation.rank
#check @ArithCoh.TwistGeneration.FiniteTwistPresentation.map
#print axioms ArithCoh.TwistGeneration.FiniteTwistPresentation.map
#check @ArithCoh.TwistGeneration.FiniteTwistPresentation.epi
#print axioms ArithCoh.TwistGeneration.FiniteTwistPresentation.epi
#check @ArithCoh.TwistGeneration.finiteAffineKernelPresentation
#print axioms ArithCoh.TwistGeneration.finiteAffineKernelPresentation
#check @ArithCoh.TwistGeneration.finiteKernelAffineOverPresentation
#print axioms ArithCoh.TwistGeneration.finiteKernelAffineOverPresentation
#check @ArithCoh.TwistGeneration.kernel_isFinitePresentation
#print axioms ArithCoh.TwistGeneration.kernel_isFinitePresentation
#check @TwistPresentationKernelAudit.presentationOverOfAffineRestrictionFinite
#print axioms TwistPresentationKernelAudit.presentationOverOfAffineRestrictionFinite
