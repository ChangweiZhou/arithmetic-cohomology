import RequestProject.RelativeCanonical.GeometricComplexPointFibre
import RequestProject.RelativeCanonical.GeometricComplexPointSection
import RequestProject.RelativeCanonical.LocalFramePullbackSection
import RequestProject.RelativeCanonical.GeometricComplexUnitCoordinates
import RequestProject.RelativeCanonical.GeometricComplexPointSectionCoordinates
import RequestProject.RelativeCanonical.ModuleLineCoordinatesCore
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
namespace ArithCoh.Faltings.RootCoordinateRefinement
theorem coordinates_frame {X : Scheme.{0}} (F : X.Modules) (U : X.Opens)
    (A : ModuleTrivialOn F U) :
    Scheme.Modules.IsFrameOn ((A.e U le_rfl).symm 1) U := by
  intro W hW _
  have hres : F.presheaf.map (homOfLE hW).op ((A.e U le_rfl).symm 1) =
      (A.e W hW).symm 1 := by
    simpa only [ArithCoh.Geom.resO,map_one] using
      ModuleTrivialOn.symm_res A U W le_rfl hW (1 : Γ(X,U))
  rw [hres]
  have he (r : Γ(X,W)) : (A.e W hW) (r • (A.e W hW).symm 1) = r := by
    rw [map_smul,LinearEquiv.apply_symm_apply]
    exact mul_one r
  constructor
  · intro r t h
    exact (he r).symm.trans ((congrArg (A.e W hW) h).trans (he t))
  · intro z
    exact ⟨A.e W hW z,(A.e W hW).injective (he _)⟩

def actualPointCoordinates {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (A : ModuleTrivialOn F U) : GeometricComplexPointFibre F p ≃ₗ[ℂ] ℂ :=
  geometricComplexPointFibreCoordinates F p U pU hp
    (sectionFrameRestrictionUnitIso F U ((A.e U le_rfl).symm 1) (coordinates_frame F U A))

def actualPointEvaluation {X : Scheme.{0}}
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
    (hr : Set.range p ⊆ (U : Set X)) : Γ(X,U) →+* ℂ :=
  (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv.hom.comp
    (p.appLE U ⊤ (fun x _ => hr ⟨x,rfl⟩)).hom

theorem actualPointCoordinates_generator {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (hr : Set.range p ⊆ (U : Set X)) (A : ModuleTrivialOn F U) :
    actualPointCoordinates F p U pU hp A
      (geometricComplexPointSection F p U hr ((A.e U le_rfl).symm 1)) = 1 :=
  geometricComplexPointFibreCoordinates_section F p U pU hp hr
    ((A.e U le_rfl).symm 1) (coordinates_frame F U A)


theorem actualPointCoordinates_refinement {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (T U : X.Opens) (hUT : U ≤ T)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hpU : pU ≫ U.ι = p)
    (pT : Spec (CommRingCat.of ℂ) ⟶ T.toScheme) (hpT : pT ≫ T.ι = p)
    (hrU : Set.range p ⊆ (U : Set X)) (A : ModuleTrivialOn F T) :
    actualPointCoordinates F p U pU hpU (A.mono hUT) =
      actualPointCoordinates F p T pT hpT A := by
  let hrT : Set.range p ⊆ (T : Set X) := fun x hx => hUT (hrU hx)
  let g := geometricComplexPointSection F p T hrT ((A.e T le_rfl).symm 1)
  have hres : F.presheaf.map (homOfLE hUT).op ((A.e T le_rfl).symm 1) =
      ((A.mono hUT).e U le_rfl).symm 1 := by
    simpa only [ArithCoh.Geom.resO, map_one] using
      ModuleTrivialOn.symm_res A T U le_rfl hUT (1 : Γ(X,T))
  have hg : geometricComplexPointSection F p U hrU
      (((A.mono hUT).e U le_rfl).symm 1) = g := by
    rw [← hres]
    exact geometricComplexPointSection_restrict F p T U hUT hrU _
  have hT : actualPointCoordinates F p T pT hpT A g = 1 :=
    actualPointCoordinates_generator F p T pT hpT hrT A
  have hU : actualPointCoordinates F p U pU hpU (A.mono hUT) g = 1 := by
    rw [← hg]
    exact actualPointCoordinates_generator F p U pU hpU hrU (A.mono hUT)
  apply LinearEquiv.ext
  intro v
  have hv : v = actualPointCoordinates F p T pT hpT A v • g := by
    apply (actualPointCoordinates F p T pT hpT A).injective
    rw [map_smul,hT,smul_eq_mul,mul_one]
  rw [hv,map_smul,map_smul,hT,hU]
end ArithCoh.Faltings.RootCoordinateRefinement
