module

public import RequestProject.ClosedImmersion.AffineQuasicoherent
public import RequestProject.ClosedImmersion.CoherenceDescent

/-! Genuine finite affine presentation covers of finitely presented module sheaves. -/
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

instance presentationRestrict_isFinite {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] {M : X.Modules} (P : SheafOfModules.Presentation.{u} M)
    [P.IsFinite] : (Scheme.Modules.presentationRestrict f P).IsFinite := by
  dsimp [Scheme.Modules.presentationRestrict]
  infer_instance

/-- A presentation on an open restricts to a presentation on every smaller open,
using the actual restriction-composition isomorphisms. -/
def presentationOnSmallerOpen {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens}
    (h : V ≤ U) (P : SheafOfModules.Presentation.{u} (M.restrict U.ι)) :
    SheafOfModules.Presentation.{u} (M.restrict V.ι) := by
  let g := X.homOfLE h
  let e : (M.restrict U.ι).restrict g ≅ M.restrict V.ι :=
    ((Scheme.Modules.restrictFunctorComp g U.ι).app M).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr (show g ≫ U.ι = V.ι by simp [g])).app M
  exact SheafOfModules.Presentation.of_isIso.{u, u, u} e.hom
    (Scheme.Modules.presentationRestrict g P)

instance {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens}
    (h : V ≤ U) (P : SheafOfModules.Presentation.{u} (M.restrict U.ι)) [P.IsFinite] :
    (presentationOnSmallerOpen M h P).IsFinite := by
  dsimp [presentationOnSmallerOpen]
  infer_instance

/-- Mathlib finite presentation provides actual finite presentations on an affine open cover.
The finite numbers of generators and relations are retained during refinement. -/
theorem exists_isOpenCover_finitePresentation {X : Scheme.{u}} (M : X.Modules)
    [M.IsFinitePresentation] :
    ∃ (ι : Type u) (U : ι → X.Opens)
      (P : ∀ i, SheafOfModules.Presentation.{u} (M.restrict (U i).ι)),
      IsOpenCover U ∧ (∀ i, IsAffineOpen (U i)) ∧ ∀ i, (P i).IsFinite := by
  obtain ⟨q, hq⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData M
  haveI : q.IsFinitePresentation := hq
  choose κ hsub heq using fun i ↦ Opens.isBasis_iff_cover.mp X.isBasis_affineOpens (q.X i)
  let P (j : Σ i : q.I, κ i) :
      SheafOfModules.Presentation.{u} (M.restrict (Scheme.Opens.ι j.2.1)) := by
    let g := X.homOfLE (U := j.2) (V := q.X j.1) (by simp [heq, le_sSup])
    have : PreservesColimitsOfSize.{u, u} (Scheme.Modules.restrictFunctor g) := inferInstance
    let G := (Scheme.Modules.overEquiv (q.X j.1)).functor ⋙ Scheme.Modules.restrictFunctor g
    let e : SheafOfModules.overFunctor X.ringCatSheaf _ ⋙ G ≅
        Scheme.Modules.restrictFunctor (Scheme.Opens.ι j.2.1) :=
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Scheme.Modules.overFunctorEquiv _) _ ≪≫
        (Scheme.Modules.restrictFunctorComp _ _).symm ≪≫
        (Scheme.Modules.restrictFunctorCongr (by simp [g]))
    exact SheafOfModules.Presentation.of_isIso.{u, u, u} (e.app M).hom
      ((q.presentation j.1).map G (Scheme.Modules.restrictUnitIso _))
  have hP (j : Σ i : q.I, κ i) : (P j).IsFinite := by
    dsimp [P]
    infer_instance
  refine ⟨Σ i : q.I, κ i, fun j ↦ j.2, P, ?_, ?_, hP⟩
  · have cov := (TopologicalSpace.Opens.coversTop_iff q.X).mp q.coversTop
    rw [IsOpenCover] at cov ⊢
    rw [iSup_sigma, ← cov]
    refine iSup_congr fun i ↦ ?_
    rw [heq i, sSup_eq_iSup']
  · intro j
    exact hsub _ j.2.2

end ArithCoh.TwistGeneration
