module
public import RequestProject.RelativeCanonical.ArithmeticConormalFrames
public import RequestProject.RelativeCanonical.DeterminantCocycle
public import RequestProject.RelativeCanonical.PullbackLocalFrames
public import RequestProject.PNSerreDuality.Canonical

/-! Actual global determinant and normal-determinant lines of the arithmetic
surface's conormal frames, and the global adjunction candidate. Embedding
independence and the intrinsic omegaRel name are deliberately not asserted. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
namespace ArithCoh.RelativeCanonical
open ArithCoh.Geom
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

/-- The actual ambient canonical pullback used by adjunction. -/
def arithmeticAmbientCanonical (C : LCIProjectiveFlatRelativeCurve K) : C.X.Modules :=
  (Scheme.Modules.pullback C.embedding).obj (ArithCoh.Projective.omegaPN (𝓞 K) C.dimension)

theorem arithmeticAmbientCanonical_locallyRankOne (C : LCIProjectiveFlatRelativeCurve K) :
    LocallyRankOne (arithmeticAmbientCanonical C) :=
  pullback_locallyRankOne _ _ (pnTwist_locallyRankOne (𝓞 K) C.dimension (-((C.dimension : ℤ)+1)))

/-- The global actual adjunction candidate. Its intrinsic comparison is still required. -/
def omegaAdj (C : LCIProjectiveFlatRelativeCurve K) : C.X.Modules :=
  sheafTensor (arithmeticNormalDeterminant C) (arithmeticAmbientCanonical C)

end ArithCoh.RelativeCanonical
