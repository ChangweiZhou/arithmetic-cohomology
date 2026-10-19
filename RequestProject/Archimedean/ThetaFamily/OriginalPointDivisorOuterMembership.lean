import RequestProject.Archimedean.ThetaFamily.OriginalPointDivisorOuterSection
import RequestProject.Archimedean.ThetaFamily.ChosenChartOriginalPointIdeal
import RequestProject.Archimedean.ThetaFamily.MovingDivisorOuterOpen
import RequestProject.RelativeCanonical.GeometricComplexSectionSupport

/-!
# Original point-divisor outer support membership

Every actual complex point in the physical moving-divisor outer open has its
whole Spec C image inside the original algebraic two-point support complement.
The endpoints are the fixed point and the original chosen-chart moving point.

The range attachment uses equality of actual complex-valued sections when their
images meet. No topology instance is introduced or overridden. This provides
pointwise access to the original outer frame; it does not identify the analytic
outer open with a Zariski open or assert an analytification theorem for an
arbitrary complex-fibre module sheaf.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField Set Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Distinct actual complex-rational points have disjoint whole scheme-point
ranges. Thus every scheme point in the range of x lies in the actual two-point
support complement. No underlying-point injectivity hypothesis is supplied. -/
theorem originalPointDivisorOuterOpen_range_subset_of_ne
    (p q x : ComplexRationalPoint C σ) (hxp : x ≠ p) (hxq : x ≠ q) :
    Set.range x.val ⊆
      (originalPointDivisorOuterOpen C σ p q : Set (complexFibre C σ)) := by
  rintro _ ⟨z, rfl⟩
  apply (originalPointDivisorOuterOpen_mem_iff C σ p q (x.val z)).2
  constructor
  · intro hmem
    apply hxq
    apply Subtype.ext
    apply geometricComplexSection_eq_of_mem_range
      (complexFibreMap C σ) q.val x.val q.property x.property
    simpa only [Subsingleton.elim z default] using hmem
  · intro hmem
    apply hxp
    apply Subtype.ext
    apply geometricComplexSection_eq_of_mem_range
      (complexFibreMap C σ) p.val x.val p.property x.property
    simpa only [Subsingleton.elim z default] using hmem

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

open ChosenChartProduct

/-- The moving point used by the checked physical outer-open exclusion is
exactly the point whose original global ideal occurs in the attachment. -/
theorem chosenMovingDisk_point_eq_originalChartPoint (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    (q : ℂ) :
    (chosenMovingDisk C σ hSmooth p r hr hsub).movingPoint C σ hSmooth q =
      originalChartPoint C σ hSmooth p q :=
  chosenMovingDisk_point C σ hSmooth p r hr hsub q

/-- The original chart point at coordinate zero is the actual fixed point. -/
private theorem originalChartPoint_zero :
    originalChartPoint C σ hSmooth p 0 = p := by
  let d := complexFibreChosenChart C σ hSmooth p
  change ComplexFibreAffinePoint.toComplexRationalPoint C σ d.affineOpen
    (d.chart.symm 0) = p
  rw [← d.map_center, d.chart.left_inv d.mem_source]
  exact d.anchor

/-- Every physical outer point has its whole actual Spec C image inside the
original algebraic two-point support complement, with the original fixed and
moving points rather than replacement point ideals. -/
theorem movingDivisorOuterOpen_range_subset_originalPointDivisorOuterOpen
    (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    {q : ℂ} (hq : ‖q‖ < r / 4) {x : ComplexRationalPoint C σ}
    (hx : x ∈ movingDivisorOuterOpen C σ hSmooth p r hr hsub) :
    Set.range x.val ⊆
      (originalPointDivisorOuterOpen C σ p
        (originalChartPoint C σ hSmooth p q) : Set (complexFibre C σ)) := by
  apply originalPointDivisorOuterOpen_range_subset_of_ne C σ p
    (originalChartPoint C σ hSmooth p q) x
  · intro he
    have hzero : ‖(0 : ℂ)‖ < r / 4 := by
      simpa only [norm_zero] using (div_pos hr (by norm_num : (0 : ℝ) < 4))
    have hpout := movingDivisorOuterOpen_not_mem_movingPoint
      C σ hSmooth p r hr hsub hzero
    rw [chosenMovingDisk_point_eq_originalChartPoint, originalChartPoint_zero] at hpout
    exact hpout (he ▸ hx)
  · intro he
    have hqout := movingDivisorOuterOpen_not_mem_movingPoint
      C σ hSmooth p r hr hsub hq
    rw [chosenMovingDisk_point_eq_originalChartPoint] at hqout
    exact hqout (he ▸ hx)

/-- Pointwise form for the existing complexRationalPointLift API. -/
theorem movingDivisorOuterOpen_mem_originalPointDivisorOuterOpen
    (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    {q : ℂ} (hq : ‖q‖ < r / 4) {x : ComplexRationalPoint C σ}
    (hx : x ∈ movingDivisorOuterOpen C σ hSmooth p r hr hsub) :
    x.val default ∈ originalPointDivisorOuterOpen C σ p
      (originalChartPoint C σ hSmooth p q) :=
  movingDivisorOuterOpen_range_subset_originalPointDivisorOuterOpen
    C σ hSmooth p r hr hsub hq hx ⟨default, rfl⟩

end ArithCoh.Archimedean.ThetaFamily
