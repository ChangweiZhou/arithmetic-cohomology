import RequestProject.Archimedean.ThetaFamily.ChosenChartDivisorLine

/-!
# Point evaluation of the two actual divisor factors

The point is a genuine lift of the original product point to the common
inner scheme. The moving and fixed coefficients are evaluated through
their actual pullback maps. Composition of these maps and the canonical
Spec-section isomorphism give the original product evaluations.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "X" => tensorScheme C σ hSmooth p
local instance divisorEvaluationSectionAlgebra : Algebra ℂ (SectionRing C σ hSmooth p) :=
  affineSectionAlgebra (complexFibreMap C σ) (d).affineOpen

/-- The moving factor is evaluated at the same original product point. -/
theorem divisorMovingMap_pointEvaluation
    (W : (X).Opens) (w : ℂ × ℂ)
    (ℓ : Spec (CommRingCat.of ℂ) ⟶ (divisorInnerOpen C σ hSmooth p W).toScheme)
    (hℓ : ℓ ≫ (divisorInnerOpen C σ hSmooth p W).ι = productPoint C σ hSmooth p w)
    (H : Γ(X, ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (ℓ.appTop ((divisorMovingMap C σ hSmooth p W).appTop (W.ι.appTop H))) =
      evaluationGlobal C σ hSmooth p w H := by
  change (((ℓ ≫ divisorMovingMap C σ hSmooth p W) ≫ W.ι).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom H = _
  rw [Category.assoc, divisorMovingMap_ι, hℓ, productPoint,
    Scheme.ΓSpecIso_naturality]
  rfl

/-- The fixed factor is evaluated at the original point with its parameter
reset to the chosen chart center. -/
theorem divisorFixedMap_pointEvaluation
    (W : (X).Opens) (w : ℂ × ℂ)
    (ℓ : Spec (CommRingCat.of ℂ) ⟶ (divisorInnerOpen C σ hSmooth p W).toScheme)
    (hℓ : ℓ ≫ (divisorInnerOpen C σ hSmooth p W).ι = productPoint C σ hSmooth p w)
    (H : Γ(X, ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (ℓ.appTop ((divisorFixedMap C σ hSmooth p W).appTop (W.ι.appTop H))) =
      evaluationGlobal C σ hSmooth p (w.1, 0) H := by
  change (((ℓ ≫ divisorFixedMap C σ hSmooth p W) ≫ W.ι).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom H = _
  rw [Category.assoc, divisorFixedMap_ι, ← Category.assoc, hℓ,
    productPoint_parameterReset, productPoint, Scheme.ΓSpecIso_naturality]
  rfl

/-- The actual moving divisor equation has the literal coefficient `z-q`. -/
theorem divisorMovingMap_diagonalEquation_pointEvaluation
    (W : (X).Opens) (w : ℂ × ℂ)
    (ℓ : Spec (CommRingCat.of ℂ) ⟶ (divisorInnerOpen C σ hSmooth p W).toScheme)
    (hℓ : ℓ ≫ (divisorInnerOpen C σ hSmooth p W).ι = productPoint C σ hSmooth p w)
    (hz : w.1 ∈ (d).chart.target) (hq : w.2 ∈ (d).chart.target) :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (ℓ.appTop ((divisorMovingMap C σ hSmooth p W).appTop
          (W.ι.appTop (tensorGlobalSection C σ hSmooth p
            (diagonalEquation C σ hSmooth p))))) = w.1 - w.2 := by
  rw [divisorMovingMap_pointEvaluation C σ hSmooth p W w ℓ hℓ,
    evaluationGlobal_tensorGlobalSection]
  exact evaluationTensor_diagonalEquation C σ hSmooth p hz hq

/-- The actual fixed divisor equation has the literal centered coefficient `z`. -/
theorem divisorFixedMap_diagonalEquation_pointEvaluation
    (W : (X).Opens) (w : ℂ × ℂ)
    (ℓ : Spec (CommRingCat.of ℂ) ⟶ (divisorInnerOpen C σ hSmooth p W).toScheme)
    (hℓ : ℓ ≫ (divisorInnerOpen C σ hSmooth p W).ι = productPoint C σ hSmooth p w)
    (hz : w.1 ∈ (d).chart.target) :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (ℓ.appTop ((divisorFixedMap C σ hSmooth p W).appTop
          (W.ι.appTop (tensorGlobalSection C σ hSmooth p
            (diagonalEquation C σ hSmooth p))))) = w.1 := by
  have hzero : (0 : ℂ) ∈ (d).chart.target := by
    rw [← (d).map_center]
    exact (d).chart.map_source (d).mem_source
  rw [divisorFixedMap_pointEvaluation C σ hSmooth p W w ℓ hℓ,
    evaluationGlobal_tensorGlobalSection]
  simpa only [sub_zero] using
    (evaluationTensor_diagonalEquation C σ hSmooth p hz hzero)

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
