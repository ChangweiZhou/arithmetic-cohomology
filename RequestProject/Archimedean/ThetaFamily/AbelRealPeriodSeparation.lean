module

public import RequestProject.Archimedean.ThetaFamily.AbelRealPrimitiveMaximum

/-!
# Actual real periods separate holomorphic one-forms

On the explicitly connected original compact curve, vanishing real loop
periods constructs a global real primitive. Its proved maximum argument
makes it constant. In each original chart the actual holomorphic primitive
therefore has a real-part maximum; its derivative is the original form
coefficient and must vanish. This is real-period separation, with no assumed
period comparison, full-span or lattice statement.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance abelSeparationPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- Vanishing of every actual real based-loop period forces the original form zero. -/
theorem holomorphicForm_eq_zero_of_real_periods (p : ComplexRationalPoint C σ)
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)
    (hperiod : ∀ γ : Path p p, (abelPathIntegral C σ hSmooth γ ω).re = 0) : ω = 0 := by
  apply Subtype.ext
  funext i z
  change ω.val i z = 0
  by_cases hz : z ∈ (φ i).target
  · obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp (φ i).open_target z hz
    let D : AbelChartDisk C σ hSmooth := ⟨i, z, r, hr, hB⟩
    have hq : (φ i).symm z ∈ D.domain C σ hSmooth := by
      refine ⟨(φ i).map_target hz, ?_⟩
      change (φ i) ((φ i).symm z) ∈ ball z r
      rw [(φ i).right_inv hz]
      exact mem_ball_self hr
    have hmax : ∀ q, abelRealPrimitive C σ hSmooth p ω q ≤
        abelRealPrimitive C σ hSmooth p ω ((φ i).symm z) := by
      intro q
      rw [abelRealPrimitive_eq_zero C σ hSmooth p ω hperiod q,
        abelRealPrimitive_eq_zero C σ hSmooth p ω hperiod ((φ i).symm z)]
    have hm := abelRealPrimitive_chart_isMaxOn C σ hSmooth p ω hperiod hmax D hq
    have hm' : IsMaxOn (fun w => (holomorphicFormLocalPrimitive C σ hSmooth ω i z w).re)
        (ball z r) z := by
      simpa only [D, (φ i).right_inv hz] using hm
    exact derivative_eq_zero_of_realPart_isMaxOn
      (holomorphicFormLocalPrimitive_analyticOnNhd C σ hSmooth ω i hB).differentiableOn
      (mem_ball_self hr) hm'
      (holomorphicFormLocalPrimitive_hasDerivAt C σ hSmooth ω i hB (mem_ball_self hr))
  · exact ω.property.2.2 i z hz

/-- Every nonzero actual form has a nonzero real period on a genuine based loop. -/
theorem exists_loop_real_period_ne_zero (p : ComplexRationalPoint C σ)
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) (hω : ω ≠ 0) :
    ∃ γ : Path p p, (abelPathIntegral C σ hSmooth γ ω).re ≠ 0 := by
  by_contra h
  push_neg at h
  exact hω (holomorphicForm_eq_zero_of_real_periods C σ hSmooth p ω h)

end ArithCoh.Archimedean.ThetaFamily
