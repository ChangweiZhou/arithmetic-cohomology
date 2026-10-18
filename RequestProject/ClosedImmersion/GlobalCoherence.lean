module
public import RequestProject.ClosedImmersion.AffineBaseChange
public import RequestProject.ClosedImmersion.CoherenceDescent
public import RequestProject.ClosedImmersion.ChartCompatibility
public import RequestProject.ClosedImmersion.AffinePushforward
public import RequestProject.ClosedImmersion.ChartModules
public import Mathlib.AlgebraicGeometry.Noetherian

/-! Actual affine local models and global coherence of closed-immersion direct image. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
local instance (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint
local instance (X : Scheme.{u}) (V : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance (X : Scheme.{u}) (V : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance

namespace ArithCoh.ClosedImmersion
open ArithCoh.Curves
variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  (L : X.Modules) (U : Y.Opens) (hU : IsAffineOpen U)

variable [X.IsSeparated] {𝔘 : FiniteAffineCover X}

/-- Canonical tilde description of the actual chart module, derived from genuine local frames. -/
def affineChartTildeIso (A : LineBundleAtlas L 𝔘) :
    ((Scheme.Modules.pushforward i).obj L).restrict hU.fromSpec ≅
      tilde (affineChartModule i L U hU) := by
  let M := affineSourceSheaf i L U hU
  let F := (Scheme.Modules.pushforward (Spec.map (i.app U))).obj M
  haveI : M.IsQuasicoherent := lineBundle_isQuasicoherent (affineSourceAtlas i L U hU A)
  haveI : F.IsQuasicoherent := affine_pushforward_isQuasicoherent (i.app U) M
  exact affineChartPushforwardIso i L U hU ≪≫ (asIso F.fromTildeΓ).symm ≪≫
    (tilde.functor Γ(Y, U)).mapIso (affinePushforwardSectionsIso (i.app U) M)

/-- The canonical tilde model viewed on the actual affine open subscheme. -/
def affineOpenTildeModel : U.toScheme.Modules :=
  (tilde (affineChartModule i L U hU)).restrict hU.isoSpec.hom

/-- The actual direct image and its canonical affine tilde model agree on the open subscheme. -/
def affineOpenTildeIso (A : LineBundleAtlas L 𝔘) :
    ((Scheme.Modules.pushforward i).obj L).restrict U.ι ≅ affineOpenTildeModel i L U hU := by
  let F := (Scheme.Modules.pushforward i).obj L
  exact ((Scheme.Modules.restrictFunctorCongr (show hU.isoSpec.hom ≫ hU.fromSpec = U.ι by
      simp only [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc])).app F).symm ≪≫
    (Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app F ≪≫
    (Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapIso (affineChartTildeIso i L U hU A)

/-- CI7 overlap compatibility of the actual affine tilde models on any common refinement. -/
def affineChartOverlapIso (A : LineBundleAtlas L 𝔘)
    (V : Y.Opens) (hV : IsAffineOpen V) (W : Y.Opens) (hWU : W ≤ U) (hWV : W ≤ V) :
    (affineOpenTildeModel i L U hU).restrict (Y.homOfLE hWU) ≅
      (affineOpenTildeModel i L V hV).restrict (Y.homOfLE hWV) :=
  localModelOverlapIso ((Scheme.Modules.pushforward i).obj L) hWU hWV _ _
    (affineOpenTildeIso i L U hU A) (affineOpenTildeIso i L V hV A)

/-- The canonical affine chart transitions satisfy the cocycle law on triple refinements. -/
theorem affineChartOverlapIso_cocycle (A : LineBundleAtlas L 𝔘)
    (V Z W : Y.Opens) (hV : IsAffineOpen V) (hZ : IsAffineOpen Z)
    (hWU : W ≤ U) (hWV : W ≤ V) (hWZ : W ≤ Z) :
    (affineChartOverlapIso i L U hU A V hV W hWU hWV).hom ≫
      (affineChartOverlapIso i L V hV A Z hZ W hWV hWZ).hom =
        (affineChartOverlapIso i L U hU A Z hZ W hWU hWZ).hom :=
  localModelOverlapIso_cocycle ((Scheme.Modules.pushforward i).obj L) hWU hWV hWZ _ _ _
    (affineOpenTildeIso i L U hU A) (affineOpenTildeIso i L V hV A)
    (affineOpenTildeIso i L Z hZ A)

/-- Transfer an algebraic chart presentation to the actual open restriction. -/
def presentationOnAffineOfChartPresentation (A : LineBundleAtlas L 𝔘)
    (P : SheafOfModules.Presentation.{u} (tilde (affineChartModule i L U hU))) :
    SheafOfModules.Presentation.{u} (((Scheme.Modules.pushforward i).obj L).restrict U.ι) := by
  let F := (Scheme.Modules.pushforward i).obj L
  let Q := SheafOfModules.Presentation.of_isIso.{u, u, u}
    (affineChartTildeIso i L U hU A).inv P
  let e : (F.restrict hU.fromSpec).restrict hU.isoSpec.hom ≅ F.restrict U.ι :=
    ((Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app F).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr (show hU.isoSpec.hom ≫ hU.fromSpec = U.ι by
        simp only [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc])).app F
  have : CategoryTheory.Limits.PreservesColimitsOfSize.{u, u}
      (Scheme.Modules.restrictFunctor hU.isoSpec.hom) := inferInstance
  exact SheafOfModules.Presentation.of_isIso.{u, u, u} e.hom
    (Q.map (Scheme.Modules.restrictFunctor hU.isoSpec.hom)
      (Scheme.Modules.restrictUnitIso hU.isoSpec.hom))

instance (A : LineBundleAtlas L 𝔘)
    (P : SheafOfModules.Presentation.{u} (tilde (affineChartModule i L U hU))) [P.IsFinite] :
    (presentationOnAffineOfChartPresentation i L U hU A P).IsFinite := by
  dsimp [presentationOnAffineOfChartPresentation]
  infer_instance

/-- Algebraic finite presentation supplies a chosen genuine finite presentation of its tilde. -/
def finiteTildePresentation {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    [Module.FinitePresentation R M] :
    {P : SheafOfModules.Presentation.{u} (tilde M) // P.IsFinite} := by
  classical
  have h : ∃ P : SheafOfModules.Presentation.{u} (tilde M), P.IsFinite := by
    obtain ⟨s, hs, t, ht⟩ := Module.FinitePresentation.out (R := R) (M := M)
    refine ⟨presentationTilde M (s : Set M) hs (t : Set (s →₀ R)) ht, ?_⟩
    exact { isFiniteType_generators := { finite := by change Finite s; infer_instance }
            finite_relations := by change Finite t; infer_instance }
  exact ⟨h.choose, h.choose_spec⟩

/-- Every actual affine chart has a presentation, without any Noetherian hypothesis. -/
def affineOverPresentation (A : LineBundleAtlas L 𝔘) :
    SheafOfModules.Presentation.{u} (((Scheme.Modules.pushforward i).obj L).over U) :=
  Scheme.Modules.presentationOverOfRestrict _ U
    (presentationOnAffineOfChartPresentation i L U hU A
      (presentationTilde _ Set.univ (by simp) _ (Submodule.span_eq _)))

/-- CI5: actual closed-immersion direct image is quasicoherent from genuine line-bundle frames. -/
theorem closedImmersion_pushforward_isQuasicoherent (A : LineBundleAtlas L 𝔘) :
    ((Scheme.Modules.pushforward i).obj L).IsQuasicoherent := by
  let D : SheafOfModules.QuasicoherentData.{u, u, u, u} ((Scheme.Modules.pushforward i).obj L) := {
    I := Y.affineOpens
    X := fun U ↦ U.1
    coversTop := (TopologicalSpace.Opens.coversTop_iff (fun U : Y.affineOpens ↦ U.1)).mpr (iSup_affineOpens_eq_top Y)
    presentation U := affineOverPresentation i L U.1 U.2 A }
  exact D.isQuasicoherent

/-- Every affine open carries a finite presentation over a locally Noetherian target. -/
def finiteAffineOverPresentation [IsLocallyNoetherian Y] (A : LineBundleAtlas L 𝔘) :
    {P : SheafOfModules.Presentation.{u} (((Scheme.Modules.pushforward i).obj L).over U) //
      P.IsFinite} := by
  haveI : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  haveI := affineChartModule_finitePresentation i L U hU A
  let P := finiteTildePresentation (affineChartModule i L U hU)
  haveI : P.val.IsFinite := P.property
  exact ⟨Scheme.Modules.presentationOverOfRestrict _ U
    (presentationOnAffineOfChartPresentation i L U hU A P.val), inferInstance⟩

/-- CI6: finite presentation follows from the actual finite affine chart modules. -/
theorem closedImmersion_pushforward_isFinitePresentation [IsLocallyNoetherian Y]
    (A : LineBundleAtlas L 𝔘) :
    SheafOfModules.IsFinitePresentation.{u} ((Scheme.Modules.pushforward i).obj L) := by
  let D : SheafOfModules.QuasicoherentData.{u, u, u, u} ((Scheme.Modules.pushforward i).obj L) := {
    I := Y.affineOpens
    X := fun U ↦ U.1
    coversTop := (TopologicalSpace.Opens.coversTop_iff (fun U : Y.affineOpens ↦ U.1)).mpr (iSup_affineOpens_eq_top Y)
    presentation U := (finiteAffineOverPresentation i L U.1 U.2 A).val }
  haveI : D.IsFinitePresentation := {
    isFinite_presentation U := (finiteAffineOverPresentation i L U.1 U.2 A).property }
  constructor
  exact ⟨D, inferInstance⟩

end ArithCoh.ClosedImmersion
