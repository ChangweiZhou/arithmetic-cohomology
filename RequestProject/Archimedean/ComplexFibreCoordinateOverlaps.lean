module

public import RequestProject.Archimedean.ComplexFibreChartSections
public import RequestProject.Archimedean.AffinePointRestriction
public import RequestProject.TwistGeneration.CoordinateBasicOpen

/-!
# Actual coordinate nonvanishing and two-chart identities on the complex fibre

The imported `TwistGeneration.CoordinateBasicOpen` supplies the inherited
ambient identities `coordinateSection_basicOpen` and
`coordinateSection_comp_of_le`. In particular the latter needs only the two
denominator charts, even when the final numerator coordinate vanishes.

Here these identities are pulled back along the actual composite
`complexFibreι C σ ≫ C.embedding`. All restrictions and evaluations are the
existing structure-sheaf maps at genuine points over the existing complex
structure morphism. No scalar action is transported or replaced.

This module imposes no new smoothness, dimension, or compactness hypothesis.
It does not construct the finite bounded cover or assert global compactness.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.Geom

namespace ArithCoh.Archimedean

private theorem appLE_resO {X Y : Scheme} (f : X ⟶ Y)
    {U V : Y.Opens} (h : V ≤ U) {W : X.Opens} (e : W ≤ f ⁻¹ᵁ V)
    (s : Γ(Y, U)) :
    f.appLE V W e (resO h s) =
      f.appLE U W (e.trans ((Opens.map f.base).map (homOfLE h)).le) s := by
  exact congrArg (fun g : Γ(Y, U) ⟶ Γ(X, W) => g s)
    (f.map_appLE e (homOfLE h).op)

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The nonvanishing locus of the actual ratio `X_j / X_i` is precisely the
intersection of the two actual complex-fibre standard opens. -/
theorem complexFibreCurveCoordinateSection_basicOpen
    (i j : Fin (C.dimension + 1)) :
    (complexFibre C σ).basicOpen (complexFibreCurveCoordinateSection C σ i j) =
      complexFibreCurveChartOpen C σ i ⊓ complexFibreCurveChartOpen C σ j := by
  rw [complexFibreCurveCoordinateSection_eq_composite,
    ← Scheme.preimage_basicOpen, Projective.coordinateSection_basicOpen] ; rfl

/-- On an arbitrary subopen of the denominator chart, nonvanishing means
membership in the numerator chart. The restriction is the literal sheaf map. -/
theorem complexFibreCurveCoordinateSection_basicOpen_res
    (i j : Fin (C.dimension + 1)) {W : (complexFibre C σ).Opens}
    (hi : W ≤ complexFibreCurveChartOpen C σ i) :
    (complexFibre C σ).basicOpen
        (affineSectionRestriction hi (complexFibreCurveCoordinateSection C σ i j)) =
      W ⊓ complexFibreCurveChartOpen C σ j := by
  change (complexFibre C σ).basicOpen
    ((complexFibre C σ).presheaf.map (homOfLE hi).op
      (complexFibreCurveCoordinateSection C σ i j)) = _
  rw [Scheme.basicOpen_res, complexFibreCurveCoordinateSection_basicOpen,
    ← inf_assoc, inf_eq_left.mpr hi]

/-- The actual diagonal ratio is the unit section on its whole chart. -/
theorem complexFibreCurveCoordinateSection_self (i : Fin (C.dimension + 1)) :
    complexFibreCurveCoordinateSection C σ i i = 1 := by
  have h := Projective.coordinateSection_self (𝓞 K) C.dimension i le_rfl
  rw [resO_refl] at h
  rw [complexFibreCurveCoordinateSection_eq_composite, h, map_one]

/-- The ratio product law on any common subopen of just the two denominator
charts. There is no membership or invertibility hypothesis on coordinate `k`. -/
theorem complexFibreCurveCoordinateSection_comp_of_le
    (i j k : Fin (C.dimension + 1)) {W : (complexFibre C σ).Opens}
    (hi : W ≤ complexFibreCurveChartOpen C σ i)
    (hj : W ≤ complexFibreCurveChartOpen C σ j) :
    affineSectionRestriction hi (complexFibreCurveCoordinateSection C σ i j) *
        affineSectionRestriction hj (complexFibreCurveCoordinateSection C σ j k) =
      affineSectionRestriction hi (complexFibreCurveCoordinateSection C σ i k) := by
  let f := complexFibreι C σ ≫ C.embedding
  let U := Projective.standardOpen (𝓞 K) C.dimension i ⊓
    Projective.standardOpen (𝓞 K) C.dimension j
  have hW : W ≤ f ⁻¹ᵁ U := le_inf hi hj
  have h := congrArg (f.appLE U W hW)
    (Projective.coordinateSection_comp_of_le (𝓞 K) C.dimension i j k
      (W := U) inf_le_left inf_le_right)
  simp only [map_mul, appLE_resO] at h
  simpa only [f, Scheme.Hom.appLE, CommRingCat.comp_apply,
    complexFibreCurveCoordinateSection_eq_composite, affineSectionRestriction] using h

/-- At every genuine complex point of its chart, the diagonal ratio evaluates
to one under the already fixed geometric complex scalar structure. -/
theorem complexFibreCurveCoordinateSection_evaluation_self
    (i : Fin (C.dimension + 1))
    (p : AffineSchemePoint (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)) :
    AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) p
      (complexFibreCurveCoordinateSection C σ i i) = 1 := by
  simp only [complexFibreCurveCoordinateSection_self,
    AffineSchemePoint.sectionEvaluation, map_one]

/-- Nonzero complex evaluation is exactly membership of the same genuine
scheme point in the other standard chart. -/
theorem complexFibreCurveCoordinateSection_evaluation_ne_zero_iff
    (i j : Fin (C.dimension + 1))
    (p : AffineSchemePoint (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)) :
    AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) p
        (complexFibreCurveCoordinateSection C σ i j) ≠ 0 ↔
      (p.1 ≫ (complexFibreCurveChartOpen C σ i).ι) default ∈
        complexFibreCurveChartOpen C σ j := by
  rw [AffineSchemePoint.sectionEvaluation_ne_zero_iff_mem_basicOpen,
    complexFibreCurveCoordinateSection_basicOpen]
  change ((p.1 ≫ (complexFibreCurveChartOpen C σ i).ι) default ∈
      complexFibreCurveChartOpen C σ i ∧
    (p.1 ≫ (complexFibreCurveChartOpen C σ i).ι) default ∈
      complexFibreCurveChartOpen C σ j) ↔ _
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨(p.1 default).property, h⟩

/-- Actual evaluations in the two charts obey the same product law when the
points come from a genuine point of any common subopen. Coordinate `k` is arbitrary. -/
theorem complexFibreCurveCoordinateSection_evaluation_comp_of_le
    (i j k : Fin (C.dimension + 1)) {W : (complexFibre C σ).Opens}
    (hi : W ≤ complexFibreCurveChartOpen C σ i)
    (hj : W ≤ complexFibreCurveChartOpen C σ j)
    (q : AffineSchemePoint (complexFibreMap C σ) W) :
    AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
        (AffineSchemePoint.mapOfLE (complexFibreMap C σ) hi q)
        (complexFibreCurveCoordinateSection C σ i j) *
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
        (AffineSchemePoint.mapOfLE (complexFibreMap C σ) hj q)
        (complexFibreCurveCoordinateSection C σ j k) =
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
        (AffineSchemePoint.mapOfLE (complexFibreMap C σ) hi q)
        (complexFibreCurveCoordinateSection C σ i k) := by
  simp only [AffineSchemePoint.sectionEvaluation_mapOfLE]
  let ev : Γ(complexFibre C σ, W) →+* ℂ :=
    (W.topIso.inv ≫ q.1.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
  have h := congrArg ev
    (complexFibreCurveCoordinateSection_comp_of_le C σ i j k hi hj)
  simpa only [ev, map_mul, AffineSchemePoint.sectionEvaluation] using h

end ArithCoh.Archimedean
