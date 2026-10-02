module
public import RequestProject.ClosedImmersion.FinitePresentation
public import RequestProject.ClosedImmersion.OpenRestriction

/-! Finite-presentation descent for actual sheaves of modules. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
universe u
open CategoryTheory Limits
namespace SheafOfModules
variable {C : Type u} [Category.{u} C] [HasBinaryProducts C] [HasPullbacks C]
  {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X, (J.over X).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ X Y, HasSheafify ((J.over X).over Y) AddCommGrpCat.{u}]
  [∀ X Y, ((J.over X).over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X Y, ((J.over X).over Y).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]

local instance : HasWeakSheafify J AddCommGrpCat.{u} := HasSheafify.isRightAdjoint
local instance (X : C) : HasWeakSheafify (J.over X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint
local instance (X : C) (Y : Over X) :
    HasWeakSheafify ((J.over X).over Y) AddCommGrpCat.{u} := HasSheafify.isRightAdjoint

/-- Gluing actual finite local presentations preserves their finite generators and relations. -/
instance QuasicoherentData.bind_isFinitePresentation
    (M : SheafOfModules.{u} R) {I : Type u}
    (X : I → C) (hX : J.CoversTop X)
    (D : ∀ i, QuasicoherentData.{u} (M.over (X i))) [∀ i, (D i).IsFinitePresentation] :
    (QuasicoherentData.bind M X hX D).IsFinitePresentation where
  isFinite_presentation ij := by
    dsimp [QuasicoherentData.bind]
    infer_instance

/-- Finite presentation is local for a genuine covering family on the actual ringed site. -/
theorem IsFinitePresentation.of_coversTop
    (M : SheafOfModules.{u} R) {I : Type u}
    (X : I → C) (hX : J.CoversTop X) [∀ i, IsFinitePresentation (M.over (X i))] :
    IsFinitePresentation M := by
  let D (i : I) := (IsFinitePresentation.exists_quasicoherentData (M.over (X i))).choose
  haveI (i : I) : (D i).IsFinitePresentation :=
    (IsFinitePresentation.exists_quasicoherentData (M.over (X i))).choose_spec
  constructor
  exact ⟨QuasicoherentData.bind M X hX D, inferInstance⟩

end SheafOfModules

local instance (X : AlgebraicGeometry.Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance (X : AlgebraicGeometry.Scheme.{u}) (V : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

namespace AlgebraicGeometry.Scheme.Modules
open TopologicalSpace
variable {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)

/-- Convert a genuine presentation on the actual open subscheme into one on the over site. -/
def presentationOverOfRestrict (P : SheafOfModules.Presentation.{u} (M.restrict U.ι)) :
    SheafOfModules.Presentation.{u} (M.over U) := by
  let e := overEquiv U
  let α : M.over U ≅ e.inverse.obj (M.restrict U.ι) :=
    e.unitIso.app (M.over U) ≪≫ e.inverse.mapIso ((overFunctorEquiv U).app M)
  exact SheafOfModules.Presentation.of_isIso.{u, u, u} α.inv
    (P.map e.inverse (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf))

instance (P : SheafOfModules.Presentation.{u} (M.restrict U.ι)) [P.IsFinite] :
    (presentationOverOfRestrict M U P).IsFinite := by
  dsimp [presentationOverOfRestrict]
  infer_instance

end AlgebraicGeometry.Scheme.Modules
