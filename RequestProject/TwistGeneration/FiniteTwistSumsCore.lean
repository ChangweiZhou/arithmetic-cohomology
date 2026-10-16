module

public import RequestProject.ProjectiveTwists.PNTwist
public import RequestProject.ClosedImmersion.CoherenceDescent
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! Actual sums of canonical projective twists and their proved local presentations.
Each standard-chart restriction is identified with the genuine free module sheaf.
No coherence or local freeness of the sum is assumed. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open ArithCoh.Projective

local instance finiteTwistSumsHasWeakSheafify (X : Scheme.{0}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance finiteTwistSumsHasWeakSheafifyOver (X : Scheme.{0}) (V : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance finiteTwistSumsWEqualsLocallyBijectiveOver (X : Scheme.{0}) (V : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{0} :=
  inferInstance

namespace ArithCoh.TwistGeneration
variable (R : Type) [CommRing R] (N : ℕ) {A : Type} (n : A → ℤ)

/-- The actual categorical sum of canonical projective twists. -/
def twistSum : (space R N).Modules := ∐ fun a => PNTwist R N (n a)

/-- The genuine coproduct injection from a twist summand. -/
def twistSumι (a : A) : PNTwist R N (n a) ⟶ twistSum R N n :=
  Sigma.ι (fun a => PNTwist R N (n a)) a

/-- Maps from the sum are constructed by the actual coproduct universal property. -/
def twistSumDesc {F : (space R N).Modules}
    (f : ∀ a, PNTwist R N (n a) ⟶ F) : twistSum R N n ⟶ F := Sigma.desc f

@[reassoc (attr := simp)] theorem twistSumι_desc {F : (space R N).Modules}
    (f : ∀ a, PNTwist R N (n a) ⟶ F) (a : A) :
    twistSumι R N n a ≫ twistSumDesc R N n f = f a := Sigma.ι_desc f a

/-- Component evaluation holds on every actual open set. -/
@[simp] theorem twistSumDesc_app_ι {F : (space R N).Modules}
    (f : ∀ a, PNTwist R N (n a) ⟶ F) (a : A) (W : (space R N).Opens)
    (s : Γ(PNTwist R N (n a), W)) :
    (twistSumDesc R N n f).app W ((twistSumι R N n a).app W s) = (f a).app W s := by
  change (twistSumι R N n a ≫ twistSumDesc R N n f).app W s = _
  rw [twistSumι_desc]

/-- The actual image of a canonical summand frame on a standard affine chart. -/
def twistSumFrame (a : A) (i : Fin (N + 1)) :
    Γ(twistSum R N n, standardOpen R N i) :=
  (twistSumι R N n a).app (standardOpen R N i)
    ((twistChartSections R N (n a) i le_rfl).symm 1)

@[simp] theorem twistSumDesc_app_frame {F : (space R N).Modules}
    (f : ∀ a, PNTwist R N (n a) ⟶ F) (a : A) (i : Fin (N + 1)) :
    (twistSumDesc R N n f).app (standardOpen R N i) (twistSumFrame R N n a i) =
      (f a).app (standardOpen R N i)
        ((twistChartSections R N (n a) i le_rfl).symm 1) :=
  twistSumDesc_app_ι R N n f a (standardOpen R N i) _

/-- Restriction of the actual sum is the actual free sheaf on its summand index.
This uses preservation of coproducts and the canonical twist frames. -/
def twistSumRestrictIso (i : Fin (N + 1)) :
    (twistSum R N n).restrict (standardOpen R N i).ι ≅
      SheafOfModules.free (R := (standardOpen R N i).toScheme.ringCatSheaf) A := by
  haveI : PreservesColimitsOfSize.{0, 0}
      (Scheme.Modules.restrictFunctor (standardOpen R N i).ι) := inferInstance
  exact PreservesCoproduct.iso (Scheme.Modules.restrictFunctor (standardOpen R N i).ι)
      (fun a => PNTwist R N (n a)) ≪≫
    Sigma.mapIso (fun a => PNTwist_restrict R N (n a) i)

/-- An actual presentation of the sum on each standard chart. -/
def twistSumRestrictPresentation (i : Fin (N + 1)) :
    SheafOfModules.Presentation ((twistSum R N n).restrict (standardOpen R N i).ι) :=
  (SheafOfModules.presentationFree
    (R := (standardOpen R N i).toScheme.ringCatSheaf) A).of_isIso
      (twistSumRestrictIso R N n i).inv

instance [Finite A] (i : Fin (N + 1)) :
    (twistSumRestrictPresentation R N n i).IsFinite := by
  dsimp [twistSumRestrictPresentation]
  infer_instance

/-- Genuine chart-local presentations define the quasicoherent structure. -/
def twistSumQuasicoherentData : SheafOfModules.QuasicoherentData.{0, 0, 0, 0}
    (twistSum R N n) where
  I := Fin (N + 1)
  X := standardOpen R N
  coversTop := (TopologicalSpace.Opens.coversTop_iff (standardOpen R N)).mpr
    (standardOpen_covers R N)
  presentation i := Scheme.Modules.presentationOverOfRestrict _ _
    (twistSumRestrictPresentation R N n i)

instance [Finite A] : (twistSumQuasicoherentData R N n).IsFinitePresentation where
  isFinite_presentation i := by
    dsimp [twistSumQuasicoherentData]
    infer_instance

/-- Arbitrary sums of these canonical twists are genuinely quasicoherent. -/
instance twistSum_isQuasicoherent : (twistSum R N n).IsQuasicoherent :=
  (twistSumQuasicoherentData R N n).isQuasicoherent

/-- Finite sums of the actual canonical twists are genuinely finitely presented. -/
instance twistSum_isFinitePresentation [Finite A] :
    SheafOfModules.IsFinitePresentation (twistSum R N n) := by
  constructor
  exact ⟨twistSumQuasicoherentData R N n, inferInstance⟩

end ArithCoh.TwistGeneration
