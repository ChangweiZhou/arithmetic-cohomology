import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalOuterFrame
import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalPoint
import RequestProject.Archimedean.ThetaFamily.OriginalPointDivisorOuterMembership

/-!
# Actual pair points in the global divisor-family outer open

The whole image of Spec C is retained. The diagonal exclusion follows from
its two original projections and equality of actual complex-valued sections;
the fixed exclusion follows through the actual first projection. The physical
outer product cover therefore lands in the same global family frame open.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Set Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local notation "X" => complexFibre C σ
local notation "f" => complexFibreMap C σ
local notation "Y" => oneGraphTotal f

/-- The original global outer open is exactly the complement of the
actual diagonal image and the first-coordinate fixed-point image. -/
theorem originalGlobalDivisorOuterOpen_mem_iff (p : ComplexRationalPoint C σ)
    (y : Y) :
    y ∈ originalGlobalDivisorOuterOpen C σ p ↔
      y ∉ Set.range (oneGraphSection f) ∧
        oneGraphFirst f y ∉ Set.range p.val := by
  letI : IsProper f := complexFibreMap_isProper C σ
  letI : IsClosedImmersion (oneGraphSection f) :=
    inferInstance
  letI : IsClosedImmersion p.val :=
    AlgebraicGeometry.isClosedImmersion_of_comp_eq_id f p.val p.property
  change (y ∉ Set.range (oneGraphSection f).ker.subschemeι ∧
    oneGraphFirst f y ∉ Set.range p.val.ker.subschemeι) ↔ _
  rw [(oneGraphSection f).ker.range_subschemeι, p.val.ker.range_subschemeι,
    Scheme.Hom.support_ker, Scheme.Hom.support_ker,
    (oneGraphSection f).isClosedEmbedding.isClosed_range.closure_eq,
    p.val.isClosedEmbedding.isClosed_range.closure_eq]

/-- Distinct original points exclude the whole original pair-point image
from both actual supports. -/
theorem originalGlobalDivisorOuterOpen_range_subset_of_ne
    (p x q : ComplexRationalPoint C σ) (hxp : x ≠ p) (hxq : x ≠ q) :
    Set.range (originalDivisorPairPoint C σ x q) ⊆
      (originalGlobalDivisorOuterOpen C σ p : Set Y) := by
  rintro _ ⟨z, rfl⟩
  apply (originalGlobalDivisorOuterOpen_mem_iff C σ p _).2
  constructor
  · rintro ⟨y, hy⟩
    have hl := congrArg (oneGraphFirst f) hy
    have hr := congrArg (oneGraphProjection f) hy
    change (oneGraphSection f ≫ oneGraphFirst f) y =
      (originalDivisorPairPoint C σ x q ≫ oneGraphFirst f) z at hl
    change (oneGraphSection f ≫ oneGraphProjection f) y =
      (originalDivisorPairPoint C σ x q ≫ oneGraphProjection f) z at hr
    rw [oneGraphSection_first, originalDivisorPairPoint_first] at hl
    rw [oneGraphSection_projection, originalDivisorPairPoint_projection] at hr
    apply hxq
    apply Subtype.ext
    apply geometricComplexSection_eq_of_mem_range f q.val x.val q.property x.property
    have he : x.val z = q.val z := hl.symm.trans hr
    simpa only [Subsingleton.elim z default] using
      (show x.val z ∈ Set.range q.val from ⟨z, he.symm⟩)
  · intro hmem
    apply hxp
    apply Subtype.ext
    apply geometricComplexSection_eq_of_mem_range f p.val x.val p.property x.property
    have he : oneGraphFirst f (originalDivisorPairPoint C σ x q z) = x.val z := by
      change (originalDivisorPairPoint C σ x q ≫ oneGraphFirst f) z = _
      rw [originalDivisorPairPoint_first]
    rw [he] at hmem
    simpa only [Subsingleton.elim z default] using hmem

/-- Every point of the fixed physical outer cover has its actual pair point
inside the genuine global outer frame open for every allowed parameter. -/
theorem movingDivisorOuterOpen_range_subset_globalDivisorOuterOpen
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    {a : ℂ} (ha : ‖a‖ < r / 4) {x : ComplexRationalPoint C σ}
    (hx : x ∈ movingDivisorOuterOpen C σ hSmooth p r hr hsub) :
    Set.range (originalDivisorPairPoint C σ x
      (ChosenChartProduct.originalChartPoint C σ hSmooth p a)) ⊆
        (originalGlobalDivisorOuterOpen C σ p : Set Y) := by
  have hmem := movingDivisorOuterOpen_mem_originalPointDivisorOuterOpen
    C σ hSmooth p r hr hsub ha hx
  have hn := (originalPointDivisorOuterOpen_mem_iff C σ p
    (ChosenChartProduct.originalChartPoint C σ hSmooth p a) (x.val default)).1 hmem
  apply originalGlobalDivisorOuterOpen_range_subset_of_ne C σ p x
    (ChosenChartProduct.originalChartPoint C σ hSmooth p a)
  · intro he
    apply hn.2
    rw [he]
    exact ⟨default, rfl⟩
  · intro he
    apply hn.1
    rw [he]
    exact ⟨default, rfl⟩

end ArithCoh.Archimedean.ThetaFamily
