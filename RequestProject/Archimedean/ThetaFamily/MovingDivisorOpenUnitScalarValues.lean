import RequestProject.Archimedean.ThetaFamily.MovingDivisorLogarithmicSections
import RequestProject.Archimedean.ComplexFibreCanonicalUnitMetric

/-!
# Scalar values of the actual moving-divisor unit-line potentials

Evaluation uses the one genuine canonical algebraic
unit frame, with a coordinate chart centered at each actual point. Recovery
in any canonical-unit chart identifies these values with the original
section coefficients. No open scalar equivalence is introduced.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Set Metric TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance openUnitScalarPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

/-- Evaluate an actual open unit-line section in its genuine canonical unit frame. -/
def complexFibreOpenUnitScalarValue
    (Ω : ComplexFibreAnalyticOpen C σ)
    (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O Ω)
    (x : Ω) : ℂ :=
  let j := complexFibreCanonicalUnitFrameChart C σ x.val
  let ψ := complexFibreOpenLineFrameChart C σ hSmooth O Ω j
  s.val j ⟨ψ x.val, ψ.map_source
    ⟨complexFibreLineFrameChart_mem_source C σ hSmooth O j, x.property⟩⟩

/-- Every canonical-unit chart containing the same point recovers this scalar. -/
theorem complexFibreOpenUnitScalarValue_unitFrame
    (Ω : ComplexFibreAnalyticOpen C σ)
    (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O Ω)
    (q : ComplexRationalPoint C σ) (x : Ω)
    (hx : x.val ∈ (complexFibreLineFrameChart C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ q)).source) :
    complexFibreOpenUnitScalarValue C σ hSmooth Ω s x =
      s.val (complexFibreCanonicalUnitFrameChart C σ q)
        ⟨(complexFibreOpenLineFrameChart C σ hSmooth O Ω
            (complexFibreCanonicalUnitFrameChart C σ q)) x.val,
          (complexFibreOpenLineFrameChart C σ hSmooth O Ω
            (complexFibreCanonicalUnitFrameChart C σ q)).map_source ⟨hx, x.property⟩⟩ := by
  let i := complexFibreCanonicalUnitFrameChart C σ q
  let j := complexFibreCanonicalUnitFrameChart C σ x.val
  let φ := complexFibreLineFrameChart C σ hSmooth O
  let ψ := complexFibreOpenLineFrameChart C σ hSmooth O Ω
  have hxi : x.val ∈ (ψ i).source := ⟨hx, x.property⟩
  have hxj : x.val ∈ (ψ j).source :=
    ⟨complexFibreLineFrameChart_mem_source C σ hSmooth O j, x.property⟩
  have hz : (ψ i) x.val ∈ ((ψ i).symm.trans (ψ j)).source := by
    refine ⟨(ψ i).map_source hxi, ?_⟩
    change (ψ i).symm ((ψ i) x.val) ∈ (ψ j).source
    rw [(ψ i).left_inv hxi]
    exact hxj
  have h := s.property.2 i j ((ψ i) x.val) hz
  have harg :
      (⟨((ψ i).symm.trans (ψ j)) ((ψ i) x.val), (ψ j).map_source hz.2⟩ :
        {z : ℂ // z ∈ (ψ j).target}) =
      ⟨(ψ j) x.val, (ψ j).map_source hxj⟩ := by
    apply Subtype.ext
    change (ψ j) ((ψ i).symm ((ψ i) x.val)) = (ψ j) x.val
    rw [(ψ i).left_inv hxi]
  rw [harg] at h
  have hc : complexFibreLineFrameCoefficient C σ hSmooth O i j ((ψ i) x.val) = 1 := by
    change complexFibreLineFrameCoefficient C σ hSmooth O i j ((φ i) x.val) = 1
    rw [complexFibreLineFrameCoefficient_apply C σ hSmooth O i j x.val hx hxj.1]
    exact complexLineTransitionAt_self C σ (complexFibreCanonicalUnitFrame C σ) x.val hx.2
  rw [hc, one_mul] at h
  exact h.symm

/-- On a fixed canonical-unit target the scalar is the literal section coefficient. -/
theorem complexFibreOpenUnitScalarValue_in_chart
    (Ω : ComplexFibreAnalyticOpen C σ)
    (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O Ω)
    (q : ComplexRationalPoint C σ)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O Ω
      (complexFibreCanonicalUnitFrameChart C σ q)).target}) :
    complexFibreOpenUnitScalarValue C σ hSmooth Ω s
      ⟨(complexFibreOpenLineFrameChart C σ hSmooth O Ω
          (complexFibreCanonicalUnitFrameChart C σ q)).symm z.val,
        ((complexFibreOpenLineFrameChart C σ hSmooth O Ω
          (complexFibreCanonicalUnitFrameChart C σ q)).map_target z.property).2⟩ =
      s.val (complexFibreCanonicalUnitFrameChart C σ q) z := by
  let i := complexFibreCanonicalUnitFrameChart C σ q
  let ψ := complexFibreOpenLineFrameChart C σ hSmooth O Ω i
  rw [complexFibreOpenUnitScalarValue_unitFrame C σ hSmooth Ω s q
    ⟨ψ.symm z.val, (ψ.map_target z.property).2⟩ (ψ.map_target z.property).1]
  apply congrArg (s.val i)
  apply Subtype.ext
  exact ψ.right_inv z.property

namespace ThetaFamily

open ChosenChartProduct

variable (p : ComplexRationalPoint C σ)
  (r : ℝ) (hr : 0 < r)
  (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
  (a : ℂ) (ha : ‖a‖ < r / 4)

/-- The original scalar potentials have the positive normalized logarithmic jump. -/
theorem movingDivisorOpenUnitScalarValue_coboundary
    (x : movingDivisorLogOverlap C σ hSmooth p r hr hsub) :
    complexFibreOpenUnitScalarValue C σ hSmooth
        (movingDivisorOuterOpen C σ hSmooth p r hr hsub)
        (movingDivisorOuterSection C σ hSmooth p r hr hsub a ha)
        ⟨x.val, x.property.2⟩ -
      complexFibreOpenUnitScalarValue C σ hSmooth
        (movingDivisorInnerOpen C σ hSmooth p r hr hsub)
        (movingDivisorInnerSection C σ hSmooth p r hr hsub a ha)
        ⟨x.val, x.property.1⟩ =
      divisorLogCocycle a
        ((complexFibreLineFrameChart C σ hSmooth O
          (complexFibreCanonicalUnitFrameChart C σ p)) x.val) := by
  let i := complexFibreCanonicalUnitFrameChart C σ p
  let φ := complexFibreLineFrameChart C σ hSmooth O i
  have hxp : x.val ∈ φ.source := x.property.1.1
  rw [complexFibreOpenUnitScalarValue_unitFrame C σ hSmooth
    (movingDivisorOuterOpen C σ hSmooth p r hr hsub)
    (movingDivisorOuterSection C σ hSmooth p r hr hsub a ha)
    p ⟨x.val, x.property.2⟩ hxp,
    complexFibreOpenUnitScalarValue_unitFrame C σ hSmooth
      (movingDivisorInnerOpen C σ hSmooth p r hr hsub)
      (movingDivisorInnerSection C σ hSmooth p r hr hsub a ha)
      p ⟨x.val, x.property.1⟩ hxp]
  rw [movingDivisorOuterSection_apply_self, movingDivisorInnerSection_apply_self]
  exact movingDivisorOuterPotential_sub_inner r hr a (φ x.val)

end ThetaFamily
end ArithCoh.Archimedean
