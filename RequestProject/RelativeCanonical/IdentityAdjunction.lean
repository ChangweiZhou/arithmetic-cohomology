module
public import RequestProject.RelativeCanonical.ArithmeticIdealCoherence
public import RequestProject.RelativeCanonical.GlobalConormalCharts
public import RequestProject.RelativeCanonical.ModuleRankFrames
public import RequestProject.RelativeCanonical.ZeroCodimension
public import RequestProject.PNSerreDuality.Canonical

/-! Actual identity-embedding adjunction, including the P¹ canonical-line test. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
local instance (X : Scheme.{0}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance (X : Scheme.{0}) (U : X.Opens) :
    HasSheafify ((_root_.Opens.grothendieckTopology X).over U) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := (_root_.Opens.grothendieckTopology X).over U) (D := AddCommGrpCat.{0})
local instance (X : Scheme.{0}) (U : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{0} :=
  inferInstance
namespace ArithCoh.RelativeCanonical

lemma identityIdeal_isQuasicoherent (X : Scheme.{0}) :
    (immersionIdealSheaf (𝟙 X)).IsQuasicoherent := by
  haveI : (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent :=
    SheafOfModules.Presentation.isQuasicoherent SheafOfModules.presentationUnit
  haveI : ((Scheme.Modules.pushforward (𝟙 X)).obj
      (SheafOfModules.unit X.ringCatSheaf)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((Scheme.Modules.pushforwardId X).app (SheafOfModules.unit X.ringCatSheaf)).symm
      (show (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent from inferInstance)
  exact ArithCoh.TwistGeneration.kernel_isQuasicoherent (structureSheafMap (𝟙 X))

def identityConormalCover (X : Scheme.{0}) (j : X.affineOpens) : X.Opens :=
  (𝟙 X) ⁻¹ᵁ j.1

def identityConormalCoordinates (X : Scheme.{0}) (j : X.affineOpens) :
    ModuleRankFrameOn (immersionConormalSheaf (𝟙 X)) (identityConormalCover X j) 0 := by
  haveI := identityIdeal_isQuasicoherent X
  exact moduleRankFrameOfRestrictionIso ((identityRegularImmersionAtlas X).globalConormalFrame j)

/-- The adjunction construction uses the actual identity-embedding conormal. -/
def identityAdjunctionLine (X : Scheme.{0}) (W : X.Modules) : X.Modules :=
  sheafTensor (normalDeterminantLine (identityConormalCover X) (identityConormalCoordinates X))
    ((Scheme.Modules.pullback (𝟙 X)).obj W)

def identityAdjunctionIso (X : Scheme.{0}) (W : X.Modules) :
    identityAdjunctionLine X W ≅ W :=
  zeroCodimensionAdjunctionIso (identityConormalCover X) (identityConormalCoordinates X)
    (identityRegularImmersionAtlas X).cover _ ≪≫ (Scheme.Modules.pullbackId X).app W

/-- P¹ with its identity embedding gives the established O(-2), through actual adjunction. -/
def p1IdentityAdjunctionIso (R : Type) [CommRing R] :
    identityAdjunctionLine (ArithCoh.Projective.space R 1) (ArithCoh.Projective.omegaPN R 1) ≅
      ArithCoh.Projective.PNTwist R 1 (-2) :=
  identityAdjunctionIso _ _ ≪≫ eqToIso (ArithCoh.Projective.omegaPN_one R)
end ArithCoh.RelativeCanonical
