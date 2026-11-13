import RequestProject.SerreLambda.ArithmeticSerreTarget
import RequestProject.Archimedean.OriginalTensorPullbackNormalization

/-!
# Rigidification of an actual line-sheaf family

For a genuine section z of π, the family is tensored by the pullback of
the inverse of its restriction along z. The base-point trivialization is
constructed from the actual tensor-pullback and inverse-evaluation maps.
There is no supplied trivialization, cohomology or representability premise.
Rigidification is not asserted to preserve a cohomological determinant:
the base-line Euler-characteristic factor must be retained downstream.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization

namespace ArithCoh.Archimedean.ThetaFamily

variable {X Y : Scheme.{0}}

/-- The established tensor-pullback map on a common genuine frame cover.
The cover is produced from local rank one, not supplied as compatibility data. -/
def lineTensorPullbackIso (f : Y ⟶ X) (L M : X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) :
    (Scheme.Modules.pullback f).obj (sheafTensor L M) ≅
      sheafTensor ((Scheme.Modules.pullback f).obj L)
        ((Scheme.Modules.pullback f).obj M) := by
  choose UL hxL tL using hL
  choose UM hxM tM using hM
  let U : X → X.Opens := fun x => UL x ⊓ UM x
  have hU : (⨆ x, U x) = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hxL x, hxM x⟩
  let A : ∀ x, ModuleTrivialOn L (U x) := fun x =>
    (lineCoordinatesOfRestrictionIso (tL x).some).mono inf_le_left
  let B : ∀ x, ModuleTrivialOn M (U x) := fun x =>
    (lineCoordinatesOfRestrictionIso (tM x).some).mono inf_le_right
  exact originalTensorPullbackIso f U A B hU

variable {S : Scheme.{0}} (π : X ⟶ S) (z : S ⟶ X) (hz : z ≫ π = 𝟙 S)

/-- Cancellation along the actual section identity. -/
def sectionPullbackBaseIso (M : S.Modules) :
    (Scheme.Modules.pullback z).obj ((Scheme.Modules.pullback π).obj M) ≅ M :=
  (Scheme.Modules.pullbackComp z π).app M ≪≫
    (Scheme.Modules.pullbackCongr hz).app M ≪≫
    (Scheme.Modules.pullbackId S).app M

variable (N : X.Modules) (hN : LocallyRankOne N)

/-- The actual base-point restriction line. -/
abbrev familyBaseLine : S.Modules := (Scheme.Modules.pullback z).obj N

include hN in
theorem familyBaseLine_locallyRankOne : LocallyRankOne (familyBaseLine z N) :=
  pullback_locallyRankOne z N hN

/-- The actual inverse line on the parameter scheme. -/
abbrev familyBaseInverse : S.Modules :=
  lineInverse (familyBaseLine z N) (familyBaseLine_locallyRankOne z N hN)

/-- The original family normalized by its own base-point restriction. -/
def rigidifiedFamily : X.Modules :=
  sheafTensor N ((Scheme.Modules.pullback π).obj (familyBaseInverse z N hN))

theorem rigidifiedFamily_locallyRankOne : LocallyRankOne (rigidifiedFamily π z N hN) :=
  sheafTensor_locallyRankOne _ _ hN
    (pullback_locallyRankOne π _ (lineInverse_locallyRankOne _ _))

/-- The normalization has a constructed base-point trivialization, obtained
by evaluation of the genuine restriction line against its genuine inverse. -/
def rigidifiedFamily_trivialization :
    (Scheme.Modules.pullback z).obj (rigidifiedFamily π z N hN) ≅
      SheafOfModules.unit S.ringCatSheaf :=
  lineTensorPullbackIso z N
      ((Scheme.Modules.pullback π).obj (familyBaseInverse z N hN)) hN
      (pullback_locallyRankOne π _ (lineInverse_locallyRankOne _ _)) ≪≫
    sheafTensorIso (Iso.refl _) (sectionPullbackBaseIso π z hz _) ≪≫
    lineInverseEvaluation (familyBaseLine z N) (familyBaseLine_locallyRankOne z N hN)

end ArithCoh.Archimedean.ThetaFamily
