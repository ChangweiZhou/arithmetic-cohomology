import RequestProject.RelativeCanonical.OriginalRelativeAdjunctionLineCore

/-!
# A common frame cover for the original arithmetic adjunction factors

The cover is the actual intersection of the original regular-immersion
conormal cover with the pullbacks of the standard projective opens. Both
coordinate systems are restrictions of their original frames: the inverse
determinant cocycle frame for the normal factor and `PNTwist_restrict` for
the ambient canonical factor. No choice of a new line frame is involved.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.OriginalAdjunctionTensorCover

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K)

/-- The actual common refinement of the original conormal and ambient covers. -/
def originalTensorCover
    (a : C.regularImmersion.ι × Fin (C.dimension + 1)) : C.X.Opens :=
  conormalCover C a.1 ⊓
    (C.embedding ⁻¹ᵁ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension a.2)

/-- The two original covers give a cover by their pairwise intersections. -/
theorem cover : (⨆ a, originalTensorCover C a) = ⊤ := by
  apply top_unique
  intro x hx
  have hxN : x ∈ ⨆ k, conormalCover C k := by
    rw [C.regularImmersion.cover]
    trivial
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hxN
  have hxA : C.embedding x ∈
      ⨆ i, ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i := by
    rw [ArithCoh.Projective.standardOpen_covers]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxA
  exact Opens.mem_iSup.mpr ⟨(k, i), hk, hi⟩

/-- The original inverse-determinant cocycle coordinates, restricted to the
actual common chart. -/
def normalCoordinates (a : C.regularImmersion.ι × Fin (C.dimension + 1)) :
    ModuleTrivialOn (arithmeticNormalDeterminant C) (originalTensorCover C a) :=
  (lineCoordinatesOfRestrictionIso
    (chartRestrictIso
      (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) a.1)).mono
        inf_le_left

/-- The pullback of the original standard-projective-twist coordinates,
restricted to the same actual common chart. -/
def ambientCoordinates (a : C.regularImmersion.ι × Fin (C.dimension + 1)) :
    ModuleTrivialOn (arithmeticAmbientCanonical C) (originalTensorCover C a) :=
  (lineCoordinatesOfRestrictionIso
    (pullbackLocalFrame C.embedding
      (ArithCoh.Projective.omegaPN (𝓞 K) C.dimension)
      (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension a.2)
      (ArithCoh.Projective.PNTwist_restrict (𝓞 K) C.dimension
        (-((C.dimension : ℤ) + 1)) a.2))).mono inf_le_right

end ArithCoh.Archimedean.OriginalAdjunctionTensorCover
