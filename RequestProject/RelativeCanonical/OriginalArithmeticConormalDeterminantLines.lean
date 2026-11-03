module

public import RequestProject.RelativeCanonical.OriginalGlobalConormalFrames
public import RequestProject.RelativeCanonical.DeterminantCocycleCore
public import RequestProject.RelativeCanonical.PullbackLocalFramesCore

@[expose] public section

/-! Actual determinant and inverse-determinant lines assembled from the original
arithmetic embedding conormal frames. Intrinsic exterior and adjunction comparisons
remain separate. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.Geom
namespace ArithCoh.Mumford.OriginalConormal
variable {K : Type} [Field K] [NumberField K]

abbrev conormalCover (C : LCIProjectiveFlatRelativeCurve K) (j : C.regularImmersion.ι) :
    C.X.Opens := C.embedding ⁻¹ᵁ C.regularImmersion.U j

def conormalCoordinates (C : LCIProjectiveFlatRelativeCurve K) (j : C.regularImmersion.ι) :
    ModuleRankFrameOn (immersionConormalSheaf C.embedding) (conormalCover C j) C.codimension :=
  moduleRankFrameOfRestrictionIso (arithmeticConormalFrame C j)

/-- A global sheaf formed from determinants of actual conormal frame changes. -/
def arithmeticConormalDeterminant (C : LCIProjectiveFlatRelativeCurve K) : C.X.Modules :=
  determinantLine (conormalCover C) (conormalCoordinates C)

/-- The global line formed with the inverse-determinant transition convention. -/
def arithmeticNormalDeterminant (C : LCIProjectiveFlatRelativeCurve K) : C.X.Modules :=
  normalDeterminantLine (conormalCover C) (conormalCoordinates C)

theorem arithmeticConormalDeterminant_locallyRankOne (C : LCIProjectiveFlatRelativeCurve K) :
    LocallyRankOne (arithmeticConormalDeterminant C) := by
  intro x
  have hx : x ∈ ⨆ j, conormalCover C j := by rw [C.regularImmersion.cover]; trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  exact ⟨_, hj, ⟨chartRestrictIso (determinantCocycle (conormalCover C) (conormalCoordinates C)) j⟩⟩

theorem arithmeticNormalDeterminant_locallyRankOne (C : LCIProjectiveFlatRelativeCurve K) :
    LocallyRankOne (arithmeticNormalDeterminant C) := by
  intro x
  have hx : x ∈ ⨆ j, conormalCover C j := by rw [C.regularImmersion.cover]; trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  exact ⟨_, hj, ⟨chartRestrictIso (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) j⟩⟩


/-- The actual arithmetic determinant and normal transitions cancel. -/
theorem arithmeticConormalNormal_transition (C : LCIProjectiveFlatRelativeCurve K)
    (i j : C.regularImmersion.ι) :
    (determinantCocycle (conormalCover C) (conormalCoordinates C)).transition i j *
      (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)).transition i j = 1 :=
  determinant_normal_transition (conormalCover C) (conormalCoordinates C) i j

end ArithCoh.Mumford.OriginalConormal
