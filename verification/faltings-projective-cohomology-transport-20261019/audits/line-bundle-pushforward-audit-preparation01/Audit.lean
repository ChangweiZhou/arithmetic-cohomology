import RequestProject.ClosedImmersion.LineBundleCoherenceCore
import RequestProject.ClosedImmersion.AffineLineBundleCore
import RequestProject.ClosedImmersion.LineChartModulesCore
import RequestProject.ClosedImmersion.LinePushforwardFinitePresentationCore

set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true
set_option pp.fullNames true
universe u
open CategoryTheory AlgebraicGeometry ArithCoh.Curves ArithCoh.ClosedImmersion
namespace LineBundlePushforwardAudit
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
theorem lineBundleQuasicoherentDataFinite {X : Scheme.{u}} {L : X.Modules}
    {C : FiniteAffineCover X} (A : LineBundleAtlas L C) :
    (lineBundleQuasicoherentData A).IsFinitePresentation := by infer_instance
theorem presentationOnAffineOfChartPresentationFinite {X Y : Scheme.{u}}
    (i : X ⟶ Y) [IsClosedImmersion i] (L : X.Modules) (U : Y.Opens) (hU : IsAffineOpen U)
    [X.IsSeparated] {C : FiniteAffineCover X} (A : LineBundleAtlas L C)
    (P : SheafOfModules.Presentation.{u} (tilde (affineChartModule i L U hU))) [P.IsFinite] :
    (presentationOnAffineOfChartPresentation i L U hU A P).IsFinite := by infer_instance
end LineBundlePushforwardAudit


#check @ArithCoh.Curves.ModuleTrivialOn.overIsoUnit
#print axioms ArithCoh.Curves.ModuleTrivialOn.overIsoUnit
#check @ArithCoh.Curves.ModuleTrivialOn.restrict
#print axioms ArithCoh.Curves.ModuleTrivialOn.restrict
#check @ArithCoh.Curves.FiniteAffineCover.comapIso
#print axioms ArithCoh.Curves.FiniteAffineCover.comapIso
#check @ArithCoh.Curves.FiniteAffineCover.atlasComapIso
#print axioms ArithCoh.Curves.FiniteAffineCover.atlasComapIso
#check @ArithCoh.Curves.FiniteAffineCover.onAffineOpen
#print axioms ArithCoh.Curves.FiniteAffineCover.onAffineOpen
#check @ArithCoh.Curves.FiniteAffineCover.atlasOnAffineOpen
#print axioms ArithCoh.Curves.FiniteAffineCover.atlasOnAffineOpen
#check @ArithCoh.ClosedImmersion.lineBundleQuasicoherentData
#print axioms ArithCoh.ClosedImmersion.lineBundleQuasicoherentData
#check @ArithCoh.ClosedImmersion.lineBundle_isFinitePresentation
#print axioms ArithCoh.ClosedImmersion.lineBundle_isFinitePresentation
#check @ArithCoh.ClosedImmersion.lineBundle_isQuasicoherent
#print axioms ArithCoh.ClosedImmersion.lineBundle_isQuasicoherent
#check @LineBundlePushforwardAudit.lineBundleQuasicoherentDataFinite
#print axioms LineBundlePushforwardAudit.lineBundleQuasicoherentDataFinite
#check @ArithCoh.ClosedImmersion.finite_sections_of_lineBundleAtlas
#print axioms ArithCoh.ClosedImmersion.finite_sections_of_lineBundleAtlas
#check @ArithCoh.ClosedImmersion.finitePresentation_sections_of_lineBundleAtlas
#print axioms ArithCoh.ClosedImmersion.finitePresentation_sections_of_lineBundleAtlas
#check @ArithCoh.ClosedImmersion.affineSourceSheaf
#print axioms ArithCoh.ClosedImmersion.affineSourceSheaf
#check @ArithCoh.ClosedImmersion.affineSourceModule
#print axioms ArithCoh.ClosedImmersion.affineSourceModule
#check @ArithCoh.ClosedImmersion.affineChartModule
#print axioms ArithCoh.ClosedImmersion.affineChartModule
#check @ArithCoh.ClosedImmersion.affineSourceModuleSectionsIso
#print axioms ArithCoh.ClosedImmersion.affineSourceModuleSectionsIso
#check @ArithCoh.ClosedImmersion.affineSourceAtlas
#print axioms ArithCoh.ClosedImmersion.affineSourceAtlas
#check @ArithCoh.ClosedImmersion.affineSourceModule_finite
#print axioms ArithCoh.ClosedImmersion.affineSourceModule_finite
#check @ArithCoh.ClosedImmersion.affineChartModule_finite
#print axioms ArithCoh.ClosedImmersion.affineChartModule_finite
#check @ArithCoh.ClosedImmersion.affineChartModule_finitePresentation
#print axioms ArithCoh.ClosedImmersion.affineChartModule_finitePresentation
#check @ArithCoh.ClosedImmersion.affineChartTildeIso
#print axioms ArithCoh.ClosedImmersion.affineChartTildeIso
#check @ArithCoh.ClosedImmersion.presentationOnAffineOfChartPresentation
#print axioms ArithCoh.ClosedImmersion.presentationOnAffineOfChartPresentation
#check @ArithCoh.ClosedImmersion.finiteTildePresentation
#print axioms ArithCoh.ClosedImmersion.finiteTildePresentation
#check @ArithCoh.ClosedImmersion.finiteAffineOverPresentation
#print axioms ArithCoh.ClosedImmersion.finiteAffineOverPresentation
#check @ArithCoh.ClosedImmersion.closedImmersion_pushforward_isFinitePresentation
#print axioms ArithCoh.ClosedImmersion.closedImmersion_pushforward_isFinitePresentation
#check @LineBundlePushforwardAudit.presentationOnAffineOfChartPresentationFinite
#print axioms LineBundlePushforwardAudit.presentationOnAffineOfChartPresentationFinite
