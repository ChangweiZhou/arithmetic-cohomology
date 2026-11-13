module

public import RequestProject.TwistGeneration.AffineKernelPresentations
public import RequestProject.TwistGeneration.KernelQuasicoherentCore
public import RequestProject.TwistGeneration.KernelFinitePresentationCore
public import RequestProject.TwistGeneration.AffineFiniteSections
public import RequestProject.TwistGeneration.RestrictionKernels
public import Mathlib.AlgebraicGeometry.Noetherian
public import RequestProject.TwistGeneration.AffineFiniteSectionsCore
public import RequestProject.TwistGeneration.CoherentRestrictionCore

/-! Actual kernels of coherent module sheaves, proved from their affine module kernels. -/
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

end ArithCoh.TwistGeneration
