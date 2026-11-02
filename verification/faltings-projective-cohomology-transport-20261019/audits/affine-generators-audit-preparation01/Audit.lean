import RequestProject.TwistGeneration.LocalFinitePresentationCore
import RequestProject.TwistGeneration.AffineFiniteSectionsCore
import RequestProject.TwistGeneration.CoherentRestrictionCore
import RequestProject.TwistGeneration.StandardGeneratorsCore

universe u
open CategoryTheory AlgebraicGeometry
local instance {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) : HasSheafify J AddCommGrpCat.{u} := affineFiniteSectionsHasSheafify J
local instance {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) : HasWeakSheafify J AddCommGrpCat.{u} := HasSheafify.isRightAdjoint

noncomputable def AffineGeneratorsAudit.presentationOnSmallerOpenFinite {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens} (h : V ≤ U) (P : SheafOfModules.Presentation.{u} (M.restrict U.ι)) [P.IsFinite] : (ArithCoh.TwistGeneration.presentationOnSmallerOpen M h P).IsFinite := inferInstance

set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true
set_option pp.fullNames true

#check @ArithCoh.TwistGeneration.presentationRestrict_isFinite
#print axioms ArithCoh.TwistGeneration.presentationRestrict_isFinite
#check @ArithCoh.TwistGeneration.presentationOnSmallerOpen
#print axioms ArithCoh.TwistGeneration.presentationOnSmallerOpen
#check @ArithCoh.TwistGeneration.exists_isOpenCover_finitePresentation
#print axioms ArithCoh.TwistGeneration.exists_isOpenCover_finitePresentation
#check @AffineGeneratorsAudit.presentationOnSmallerOpenFinite
#print axioms AffineGeneratorsAudit.presentationOnSmallerOpenFinite
#check @affineFiniteSectionsHasSheafify
#print axioms affineFiniteSectionsHasSheafify
#check @ArithCoh.TwistGeneration.finite_sections_of_affineOpenPresentation
#print axioms ArithCoh.TwistGeneration.finite_sections_of_affineOpenPresentation
#check @ArithCoh.TwistGeneration.finite_sections_of_isFinitePresentation
#print axioms ArithCoh.TwistGeneration.finite_sections_of_isFinitePresentation
#check @ArithCoh.TwistGeneration.finitePresentation_sections_of_isFinitePresentation
#print axioms ArithCoh.TwistGeneration.finitePresentation_sections_of_isFinitePresentation
#check @ArithCoh.TwistGeneration.restrict_isFinitePresentation
#print axioms ArithCoh.TwistGeneration.restrict_isFinitePresentation
#check @ArithCoh.TwistGeneration.standardSections_finite
#print axioms ArithCoh.TwistGeneration.standardSections_finite
#check @ArithCoh.TwistGeneration.exists_standard_generators
#print axioms ArithCoh.TwistGeneration.exists_standard_generators
