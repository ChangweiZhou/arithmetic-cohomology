module

public import RequestProject.RelativeCanonical.ArithmeticAdjunctionLine

/-!
# The original arithmetic adjunction on a common geometric affine atlas

The arithmetic curve `C` already has TWO independent atlases that must
not be silently identified: its regular-immersion equation charts, and
the standard projective-coordinate charts of the actual ambient projective
space. The global conormal inverse-determinant line is normalized using
the first atlas; the original ambient canonical bundle O(-N-1) is normalized
using the second.

Their actual common refinement is indexed by (regular equation chart,
projective coordinate). Both local line frames below are PRODUCED from
the original sheaf isomorphisms, not postulated. In particular:
* the normal determinant frame is built from the actual conormal-sheaf
  equation frames and the inverse-determinant cocycle;
* the canonical frame is obtained by pulling back the genuine
  projective O(-N-1) frame through the original closed embedding.

We prove the actual common refinement covers C.X and reconstruct the
already existing global `omegaAdj C` as the chart-glued line with
the PRODUCT transition of these two genuine geometric factors.

This is an isomorphism of the original global module sheaf, NOT a
renaming of it as the intrinsic Grothendieck dualizing sheaf. The latter
requires an original fundamental-class/Ext comparison, and comparison
independence under different projective embeddings. The general Mumford
section, orders and metric remain separate.

SOURCE CANDIDATE: no Lean compilation, Lake or axiom audit was run.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves
open ArithCoh.Projective

namespace ArithCoh.RelativeCanonical

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

/-- The original regular-equation index together with the original
projective coordinate index. In particular no new auxiliary atlas is
imposed on C. -/
abbrev ArithmeticAdjunctionChartIndex :=
  C.regularImmersion.ι × Fin (C.dimension + 1)

/-- The true common open on the original arithmetic curve. -/
def arithmeticAdjunctionCommonOpen
    (p : ArithmeticAdjunctionChartIndex C) : C.X.Opens :=
  conormalCover C p.1 ⊓
    (C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension p.2)

theorem arithmeticAdjunctionCommonOpen_le_conormal
    (p : ArithmeticAdjunctionChartIndex C) :
    arithmeticAdjunctionCommonOpen C p ≤ conormalCover C p.1 :=
  inf_le_left

theorem arithmeticAdjunctionCommonOpen_le_projective
    (p : ArithmeticAdjunctionChartIndex C) :
    arithmeticAdjunctionCommonOpen C p ≤
      C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension p.2 :=
  inf_le_right

/-- The original regular atlas and original projective-standard atlas
have a COMMON refinement that really covers every point of the same
source arithmetic curve, including points in singular special fibres. -/
theorem arithmeticAdjunctionCommonOpen_cover :
    (⨆ p : ArithmeticAdjunctionChartIndex C,
      arithmeticAdjunctionCommonOpen C p) = ⊤ := by
  apply top_unique
  intro x hx
  have hreg : x ∈ ⨆ j : C.regularImmersion.ι, conormalCover C j := by
    rw [C.regularImmersion.cover]
    trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hreg
  have hproj :
      C.embedding x ∈
        ⨆ k : Fin (C.dimension + 1), standardOpen (𝓞 K) C.dimension k := by
    rw [standardOpen_covers]
    trivial
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hproj
  exact Opens.mem_iSup.mpr ⟨(j, k), ⟨hj, hk⟩⟩

/-- This is the actual equation-normalized normal-determinant line
frame: restrict the pre-existing canonical inverse-determinant
`chartRestrictIso` on the original regular-immersion chart. -/
def arithmeticAdjunctionCommonNormalFrame
    (p : ArithmeticAdjunctionChartIndex C) :
    ModuleTrivialOn (arithmeticNormalDeterminant C)
      (arithmeticAdjunctionCommonOpen C p) :=
  (lineCoordinatesOfRestrictionIso
    (chartRestrictIso
      (normalDeterminantCocycle
        (conormalCover C) (conormalCoordinates C)) p.1)).mono
          (arithmeticAdjunctionCommonOpen_le_conormal C p)

/-- This is the actual ambient O(-N-1) frame, pulled back through
the ORIGINAL embedding C.embedding, then restricted to the same
common open. There is no chosen trivialization or hidden comparison
with an unspecified `omega` on the source. -/
def arithmeticAdjunctionCommonAmbientFrame
    (p : ArithmeticAdjunctionChartIndex C) :
    ModuleTrivialOn (arithmeticAmbientCanonical C)
      (arithmeticAdjunctionCommonOpen C p) :=
  (lineCoordinatesOfRestrictionIso
    (pullbackLocalFrame C.embedding
      (omegaPN (𝓞 K) C.dimension)
      (standardOpen (𝓞 K) C.dimension p.2)
      (PNTwist_restrict (𝓞 K) C.dimension
        (-((C.dimension : ℤ) + 1)) p.2))).mono
          (arithmeticAdjunctionCommonOpen_le_projective C p)

/-- Actual inverse conormal determinant transition, derived from
equation-normalized conormal frames, on the common original atlas. -/
def arithmeticAdjunctionNormalCocycle :
    ChartCocycle (arithmeticAdjunctionCommonOpen C) :=
  lineFrameCocycle
    (arithmeticAdjunctionCommonOpen C)
    (arithmeticAdjunctionCommonNormalFrame C)

/-- The original projective-canonical transition derived from O(-N-1)
and the same original embedding, on the same cover. -/
def arithmeticAdjunctionAmbientCocycle :
    ChartCocycle (arithmeticAdjunctionCommonOpen C) :=
  lineFrameCocycle
    (arithmeticAdjunctionCommonOpen C)
    (arithmeticAdjunctionCommonAmbientFrame C)

/-- The intrinsic transition of the EXISTING arithmetic adjunction
candidate: normal determinant times the pulled-back projective
canonical transition. This product is forced by the original sheaves. -/
def arithmeticAdjunctionCommonCocycle :
    ChartCocycle (arithmeticAdjunctionCommonOpen C) :=
  productChartCocycle
    (arithmeticAdjunctionNormalCocycle C)
    (arithmeticAdjunctionAmbientCocycle C)

theorem arithmeticAdjunctionCommonCocycle_transition
    (p q : ArithmeticAdjunctionChartIndex C) :
    (arithmeticAdjunctionCommonCocycle C).transition p q =
      (arithmeticAdjunctionNormalCocycle C).transition p q *
        (arithmeticAdjunctionAmbientCocycle C).transition p q := rfl

/-- A GLOBAL isomorphism of actual O_X-module SHEAVES:
the original conormal-determinant adjunction is exactly the sheaf
glued from its original simultaneous equation/projective frames.
Both constituent isomorphisms and the tensor multiplication map
are built by the existing geometric sheaf/cover machinery. -/
def arithmeticAdjunctionCommonChartIso :
    omegaAdj C ≅
      chartModule (arithmeticAdjunctionCommonOpen C)
        (arithmeticAdjunctionCommonCocycle C) :=
  (sheafTensorIso
    (lineFrameIso (arithmeticAdjunctionCommonOpen C)
      (arithmeticAdjunctionCommonNormalFrame C)
      (arithmeticAdjunctionCommonOpen_cover C)).symm
    (lineFrameIso (arithmeticAdjunctionCommonOpen C)
      (arithmeticAdjunctionCommonAmbientFrame C)
      (arithmeticAdjunctionCommonOpen_cover C)).symm) ≪≫
    chartTensorIso (g := arithmeticAdjunctionNormalCocycle C)
      (g' := arithmeticAdjunctionAmbientCocycle C)
      (g'' := arithmeticAdjunctionCommonCocycle C)
      (fun _ _ => rfl)
      (arithmeticAdjunctionCommonOpen_cover C)

end ArithCoh.RelativeCanonical
