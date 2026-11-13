module

public import RequestProject.TwistGeneration.LocalFinitePresentationCore
public import RequestProject.TwistGeneration.AffineDenominators

/-! Actual open restrictions preserve finite presentation. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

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

namespace ArithCoh.TwistGeneration

/-- Actual finite local presentations restrict to actual finite local presentations. -/
theorem restrict_isFinitePresentation {X Y : Scheme.{u}} (M : X.Modules)
    [M.IsFinitePresentation] (g : Y ⟶ X) [IsOpenImmersion g] :
    (M.restrict g).IsFinitePresentation := by
  obtain ⟨ι, V, P, cov, -, hP⟩ := exists_isOpenCover_finitePresentation M
  haveI (i : ι) : (P i).IsFinite := hP i
  let P' (i : ι) : SheafOfModules.Presentation.{u} ((M.restrict g).over (g ⁻¹ᵁ V i)) := by
    let e : (M.restrict (V i).ι).restrict (g ∣_ V i) ≅
        (M.restrict g).restrict (g ⁻¹ᵁ V i).ι :=
      ((Scheme.Modules.restrictFunctorComp (g ∣_ V i) (V i).ι).app M).symm ≪≫
        (Scheme.Modules.restrictFunctorCongr (morphismRestrict_ι g (V i))).app M ≪≫
        (Scheme.Modules.restrictFunctorComp (g ⁻¹ᵁ V i).ι g).app M
    exact Scheme.Modules.presentationOverOfRestrict _ _
      (SheafOfModules.Presentation.of_isIso.{u, u, u} e.hom
        (Scheme.Modules.presentationRestrict (g ∣_ V i) (P i)))
  have hP' (i : ι) : (P' i).IsFinite := by
    dsimp [P']
    infer_instance
  let D : SheafOfModules.QuasicoherentData.{u, u, u, u} (M.restrict g) := {
    I := ι
    X := fun i ↦ g ⁻¹ᵁ V i
    coversTop := (TopologicalSpace.Opens.coversTop_iff _).mpr (g.iSup_preimage_eq_top cov)
    presentation := P' }
  haveI : D.IsFinitePresentation := { isFinite_presentation i := hP' i }
  constructor
  exact ⟨D, inferInstance⟩

end ArithCoh.TwistGeneration
