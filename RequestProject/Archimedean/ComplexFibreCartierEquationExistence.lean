import RequestProject.Archimedean.ComplexFibreCartierEquationSimpleZero
import RequestProject.Archimedean.SectionCartierEquationInChart
import RequestProject.Archimedean.SectionPointEvaluationIdeal

/-! Produce the original point's Cartier equation in the same retained
analytic chart. No local equation or derivative is supplied. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local instance equationExistenceSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- Actual original-premises Cartier equation on a produced principal
refinement through the retained chart center. -/
theorem complexFibreChosenChart_exists_cartierEquation :
    ∃ (a : ComplexFibreChartSectionRing C σ hSmooth p)
      (r : ComplexFibreAffinePoint C σ ((complexFibre C σ).basicOpen a)),
      AffineSchemePoint.mapOfLE (complexFibreMap C σ)
        ((complexFibre C σ).basicOpen_le a) r =
          (complexFibreChosenChart C σ hSmooth p).center ∧
      ∃ (hz : (0 : ℂ) ∈ (complexFibrePrincipalChart C σ hSmooth p
        ((complexFibre C σ).basicOpen a) ((complexFibre C σ).basicOpen_le a) a rfl r).target)
        (t : ComplexFibreOpenSectionRing C σ ((complexFibre C σ).basicOpen a)),
        t ∈ nonZeroDivisors (ComplexFibreOpenSectionRing C σ ((complexFibre C σ).basicOpen a)) ∧
        RingHom.ker (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p
          ((complexFibre C σ).basicOpen a) ((complexFibre C σ).basicOpen_le a) a rfl r 0).toRingHom =
            Ideal.span {t} := by
  let d := complexFibreChosenChart C σ hSmooth p
  let f := complexFibreMap C σ
  let e := d.center.val ≫ d.affineOpen.ι
  have he : e ≫ f = 𝟙 _ := by
    simpa only [e, f, Category.assoc] using d.center.property
  letI : IsProper f := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 f :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI : IsClosedImmersion (e ≫ f) := by rw [he]; infer_instance
  letI : IsClosedImmersion e := IsClosedImmersion.of_comp e f
  obtain ⟨a, ha, t, htreg, ht⟩ := section_cartier_equation_in_affine_chart f e he default
    ⟨d.affineOpen, d.isAffineOpen⟩ (d.center.val default).property
  let W := (complexFibre C σ).basicOpen a
  have i : W ≤ d.affineOpen := (complexFibre C σ).basicOpen_le a
  obtain ⟨r, hr⟩ := exists_affineSchemePoint_of_mem f W e he ha
  have hrD : AffineSchemePoint.mapOfLE f i r = d.center := by
    apply Subtype.ext
    apply (cancel_mono d.affineOpen.ι).1
    change (AffineSchemePoint.mapOfLE f i r).val ≫ d.affineOpen.ι =
      d.center.val ≫ d.affineOpen.ι
    rw [AffineSchemePoint.mapOfLE_comp_ι]
    exact hr
  let φ := complexFibrePrincipalChart C σ hSmooth p W i a rfl r
  have hs : r ∈ φ.source := by
    change r ∈ Set.univ ∧ AffineSchemePoint.mapOfLE f i r ∈ d.chart.source
    exact ⟨Set.mem_univ _, hrD ▸ d.mem_source⟩
  have hzero : φ r = 0 := by
    change d.chart (AffineSchemePoint.mapOfLE f i r) = 0
    rw [hrD]
    exact d.map_center
  have hz : (0 : ℂ) ∈ φ.target := hzero ▸ φ.map_source hs
  refine ⟨a, r, hrD, hz, t, htreg, ?_⟩
  have hi : φ.symm 0 = r := by rw [← hzero]; exact φ.left_inv hs
  have hker := affinePointEvaluation_ker_eq_sectionIdeal f e
    ⟨W, d.isAffineOpen.basicOpen a⟩ r hr
  change RingHom.ker (AffineSchemePoint.toAffineComplexPoint f
    (d.isAffineOpen.basicOpen a) (φ.symm 0)).toAlgHom.toRingHom = Ideal.span {t}
  rw [hi]
  exact hker.trans ht

end ArithCoh.Archimedean
