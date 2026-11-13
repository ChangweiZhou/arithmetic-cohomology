import RequestProject.Archimedean.ThetaFamily.ChosenChartDivisorTransition
import RequestProject.Archimedean.ThetaFamily.ChosenChartDivisorPointEvaluation

/-! Literal complex evaluation of the actual moving-divisor line transition. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean.ThetaFamily

/-- Actual open-section evaluation commutes with original restriction. -/
theorem originalOpenPointEvaluation_restrict {Y : Scheme.{0}} (V : Y.Opens)
    (q : Spec (CommRingCat.of ℂ) ⟶ V.toScheme) (H : Γ(Y, ⊤)) :
    (V.topIso.inv ≫ q.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom)
      (Y.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op H) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((q ≫ V.ι).appTop H) := by
  have h : Y.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op ≫ V.topIso.inv =
      V.ι.appTop := by
    simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appTop, ← Functor.map_comp]
    rfl
  have hc : Y.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op ≫
      V.topIso.inv ≫ q.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom =
      (q ≫ V.ι).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom := by
    rw [← Category.assoc, ← Category.assoc, h,
      ← Scheme.Hom.comp_appTop]
  exact ConcreteCategory.congr_hom hc H

namespace ChosenChartProduct
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local notation "X" => tensorScheme C σ hSmooth p
local notation "I" => Scheme.Hom.ker (tensorDiagonal C σ hSmooth p)
local notation "d" => complexFibreChosenChart C σ hSmooth p

/-- Evaluation of the literal inner-to-outer transition is (z-q)/z. Both
original divisor inclusions, the actual dual and reset pullback are retained. -/
theorem movingDivisorTransition_pointEvaluation
    (a : Γ(X, ⊤)) (v : Γ(X, (X).basicOpen a))
    (τ : Γ((I).toModules, (X).basicOpen v))
    (hτ : Scheme.Modules.IsFrameOn τ ((X).basicOpen v))
    (hinc : (I).toModulesι.app ((X).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p a v)
    (w : ℂ × ℂ) (hw : w.1 ∈ (d).chart.target ∧ w.2 ∈ (d).chart.target)
    (q : Spec (CommRingCat.of ℂ) ⟶
      (divisorOuterOpen C σ hSmooth p ((X).basicOpen v) τ hτ).toScheme)
    (hq : q ≫ (divisorOuterOpen C σ hSmooth p ((X).basicOpen v) τ hτ).ι ≫
      (divisorInnerOpen C σ hSmooth p ((X).basicOpen v)).ι =
        productPoint C σ hSmooth p w) :
    ((divisorOuterOpen C σ hSmooth p ((X).basicOpen v) τ hτ).topIso.inv ≫
      q.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom)
      (movingDivisorTransition C σ hSmooth p ((X).basicOpen v) τ hτ) =
        (w.1 - w.2) / w.1 := by
  let W := (X).basicOpen v
  let Y := (divisorInnerOpen C σ hSmooth p W).toScheme
  let V := divisorOuterOpen C σ hSmooth p W τ hτ
  let φ : Γ(Y, V) →+* ℂ :=
    (V.topIso.inv ≫ q.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
  have hH : (I).toModulesι.app W τ =
      (X).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op
        (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p)) := hinc
  have hm : φ (Units.val (divisorMovingUnit C σ hSmooth p W τ hτ)) = w.1 - w.2 := by
    rw [divisorMovingUnit, originalEquationPairLeftUnit, originalEquationUnit_val]
    change (V.topIso.inv ≫ q.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom)
      (Y.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
        (divisorMovingCoefficient C σ hSmooth p W τ hτ)) = _
    rw [originalOpenPointEvaluation_restrict,
      divisorMovingCoefficient_eq C σ hSmooth p W τ hτ _ hH]
    exact divisorMovingMap_diagonalEquation_pointEvaluation C σ hSmooth p W w
      (q ≫ V.ι) hq hw.1 hw.2
  have hf : φ (Units.val (divisorFixedUnit C σ hSmooth p W τ hτ)) = w.1 := by
    rw [divisorFixedUnit, originalEquationPairRightUnit, originalEquationUnit_val]
    change (V.topIso.inv ≫ q.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom)
      (Y.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
        (divisorFixedCoefficient C σ hSmooth p W τ hτ)) = _
    rw [originalOpenPointEvaluation_restrict,
      divisorFixedCoefficient_eq C σ hSmooth p W τ hτ _ hH]
    exact divisorFixedMap_diagonalEquation_pointEvaluation C σ hSmooth p W w
      (q ≫ V.ι) hq hw.1
  change φ (movingDivisorTransition C σ hSmooth p W τ hτ) = _
  rw [movingDivisorTransition_eq, map_mul, map_units_inv, hm, hf, div_eq_mul_inv]

end ChosenChartProduct
end ArithCoh.Archimedean.ThetaFamily
