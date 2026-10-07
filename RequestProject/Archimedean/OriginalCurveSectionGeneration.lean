module

public import RequestProject.Archimedean.ProjectiveSectionGeneration

/-!
# Coordinate generation on the original projective curve charts

For the actual projective flat relative curve over `𝓞 K`, pull the standard
projective opens and coordinate sections back along its given closed immersion.
These opens are affine and the section pullback is surjective. Naturality and
the actual structural square identify the pulled-back projective scalars with
the scalar map defined from `C.f`. The pulled-back coordinate sections therefore
generate each chart ring over this actual base-ring action.

This is an algebraic statement on the original curve. It introduces no
smoothness or projective-dimension assumption and makes no complex-base-change,
analytic chart, compactness, or Dolbeault assertion.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Geom

namespace ArithCoh.Curves.ProjectiveFlatRelativeCurve

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- The actual inverse image of a standard projective open under the given
closed immersion of the curve. -/
def curveStandardOpen (i : Fin (C.dimension + 1)) : C.X.Opens :=
  C.embedding ⁻¹ᵁ Projective.standardOpen (𝓞 K) C.dimension i

/-- Scalars are pulled back by the actual curve structure morphism and then
restricted to the chart. -/
def curveChartScalar (i : Fin (C.dimension + 1)) :
    𝓞 K →+* Γ(C.X, C.curveStandardOpen i) :=
  (resO (le_top : C.curveStandardOpen i ≤ ⊤)).comp
    (C.f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom)

/-- The actual pullback of the coordinate-ratio section `X_j / X_i`. -/
def curveCoordinateSection (i j : Fin (C.dimension + 1)) :
    Γ(C.X, C.curveStandardOpen i) :=
  C.embedding.app (Projective.standardOpen (𝓞 K) C.dimension i)
    (Projective.coordinateSection (𝓞 K) C.dimension i j)

/-- The chart is affine because it is the inverse image of an affine open
under the given closed immersion. -/
theorem curveStandardOpen_isAffine (i : Fin (C.dimension + 1)) :
    IsAffineOpen (C.curveStandardOpen i) := by
  haveI := C.closed
  exact (Projective.standardOpen_isAffine (𝓞 K) C.dimension i).preimage C.embedding

/-- The actual map of section rings on the ambient chart is surjective. -/
theorem curveSectionPullback_surjective (i : Fin (C.dimension + 1)) :
    Function.Surjective
      (C.embedding.app (Projective.standardOpen (𝓞 K) C.dimension i)) := by
  haveI := C.closed
  exact C.embedding.app_surjective _
    (Projective.standardOpen_isAffine (𝓞 K) C.dimension i)

/-- Pullback of the actual projective scalar map is exactly the scalar map
defined using `C.f`, by sheaf naturality and the curve's structural square. -/
theorem curveSectionPullback_standardChartScalar (i : Fin (C.dimension + 1)) :
    (C.embedding.app (Projective.standardOpen (𝓞 K) C.dimension i)).hom.comp
        (Projective.standardChartScalar (𝓞 K) C.dimension i) =
      C.curveChartScalar i := by
  ext r
  change C.embedding.app (Projective.standardOpen (𝓞 K) C.dimension i)
      (resO (le_top : Projective.standardOpen (𝓞 K) C.dimension i ≤ ⊤)
        ((Projective.structureMap (𝓞 K) C.dimension).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv r))) =
    resO (le_top : C.curveStandardOpen i ≤ ⊤)
      (C.f.appTop ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv r))
  rw [← C.overBase, Scheme.Hom.comp_appTop]
  exact congrArg
    (fun g : Γ(Projective.space (𝓞 K) C.dimension, ⊤) ⟶
        Γ(C.X, C.curveStandardOpen i) =>
      g ((Projective.structureMap (𝓞 K) C.dimension).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv r)))
    (C.embedding.naturality
      (homOfLE (le_top : Projective.standardOpen (𝓞 K) C.dimension i ≤ ⊤)).op)

/-- The pulled-back coordinate sections generate the actual curve chart ring
over the scalar action defined from the actual curve structure morphism. -/
theorem curveCoordinateSection_adjoin_top (i : Fin (C.dimension + 1)) :
    letI : Algebra (𝓞 K) Γ(C.X, C.curveStandardOpen i) :=
      (C.curveChartScalar i).toAlgebra
    Algebra.adjoin (𝓞 K) (Set.range (C.curveCoordinateSection i)) = ⊤ := by
  letI : Algebra (𝓞 K) Γ(C.X, C.curveStandardOpen i) :=
    (C.curveChartScalar i).toAlgebra
  letI : Algebra (𝓞 K)
      Γ(Projective.space (𝓞 K) C.dimension,
        Projective.standardOpen (𝓞 K) C.dimension i) :=
    (Projective.standardChartScalar (𝓞 K) C.dimension i).toAlgebra
  apply top_unique
  intro s hs
  clear hs
  obtain ⟨a, rfl⟩ := C.curveSectionPullback_surjective i s
  have ha : a ∈ Algebra.adjoin (𝓞 K)
      (Set.range (Projective.coordinateSection (𝓞 K) C.dimension i)) := by
    rw [Projective.coordinateSection_adjoin_top]
    trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨j, rfl⟩ := ha
    change C.curveCoordinateSection i j ∈ _
    exact Algebra.subset_adjoin ⟨j, rfl⟩
  | algebraMap r =>
    change C.embedding.app (Projective.standardOpen (𝓞 K) C.dimension i)
      (Projective.standardChartScalar (𝓞 K) C.dimension i r) ∈ _
    have h := congrArg (fun φ : 𝓞 K →+* Γ(C.X, C.curveStandardOpen i) => φ r)
      (C.curveSectionPullback_standardChartScalar i)
    rw [show C.embedding.app (Projective.standardOpen (𝓞 K) C.dimension i)
        (Projective.standardChartScalar (𝓞 K) C.dimension i r) =
      C.curveChartScalar i r from h]
    exact Subalgebra.algebraMap_mem (A := Γ(C.X, C.curveStandardOpen i)) _ r
  | add a b ha hb ha' hb' =>
    rw [map_add]
    exact add_mem ha' hb'
  | mul a b ha hb ha' hb' =>
    rw [map_mul]
    exact mul_mem ha' hb'

end ArithCoh.Curves.ProjectiveFlatRelativeCurve
