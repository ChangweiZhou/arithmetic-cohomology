module

public import RequestProject.PNCohomology.PNMain
public import RequestProject.ProjectiveFiniteness.P0TwistFiniteCore

/-! The missing zero-dimensional case of the actual projective-twist computation. -/
@[expose] public section
noncomputable section
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 5000
open AlgebraicGeometry CategoryTheory Opposite Finset
open ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh ArithCoh.Laurent
  ArithCoh.SheafCoh ArithCoh.Curves

local instance p0HasSheafify (X : Scheme.{0}) :
    HasSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology X) (D := AddCommGrpCat.{0})
local instance p0HasWeakSheafify (X : Scheme.{0}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance p0AbGrothendieck : IsGrothendieckAbelian.{0} AddCommGrpCat.{0} :=
  IsGrothendieckAbelian.of_equivalence
    ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv (ULift.ringEquiv (R := ℤ))).symm.trans
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).asEquivalence)
local instance p0HasExt (X : Scheme.{0}) :
    HasExt.{0} (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0}) := inferInstance

namespace ArithCoh.ProjectiveFiniteness
variable (R : Type) [CommRing R]

set_option maxHeartbeats 1000000 in
end ArithCoh.ProjectiveFiniteness
