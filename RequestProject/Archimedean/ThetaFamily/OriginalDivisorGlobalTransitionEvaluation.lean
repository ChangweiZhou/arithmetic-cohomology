import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalCoordinate
import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalFrameEvaluation
import RequestProject.Archimedean.ThetaFamily.ChosenChartDivisorLogCocycle

/-!
# Same-point transition of the original global divisor family

The scalar below evaluates the actual canonical outer section in the actual
inner frame of the global self-product family. Both original inclusion
coefficients are evaluated through the same original product point. Their
proved product identity gives the moving-over-fixed ratio, with the same
normalized logarithm used in the original point-divisor presentation.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite Set Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "T" => tensorScheme C σ hSmooth p
local notation "Y" => oneGraphTotal (complexFibreMap C σ)
local notation "I" => Scheme.Hom.ker (tensorDiagonal C σ hSmooth p)
local notation "J" => Scheme.Hom.ker (oneGraphSection (complexFibreMap C σ))

/-- Evaluation of the actual global-family transition at an actual overlap
point; no scalar cocycle is used to define it. -/
def originalGlobalDivisorTransitionValue (W : (T).Opens)
    (τ : Γ((I).toModules, W)) (hτ : Scheme.Modules.IsFrameOn τ W)
    (Q : Spec (CommRingCat.of ℂ) ⟶
      (originalGlobalDivisorInnerOpen C σ hSmooth p W ⊓
        originalGlobalDivisorOuterOpen C σ p).toScheme) : ℂ :=
  (((originalGlobalDivisorInnerOpen C σ hSmooth p W ⊓
      originalGlobalDivisorOuterOpen C σ p).topIso.inv ≫ Q.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom)
    (originalGlobalDivisorCoordinate C σ hSmooth p W τ hτ)

/-- The transition of the genuine global family is the original
moving-over-fixed ratio, evaluated through the same product-point lift. -/
theorem originalGlobalDivisorTransitionValue_eq_ratio
    (b : Γ(T, ⊤)) (v : Γ(T, (T).basicOpen b))
    (τ : Γ((I).toModules, (T).basicOpen v))
    (hτ : Scheme.Modules.IsFrameOn τ ((T).basicOpen v))
    (hι : (I).toModulesι.app ((T).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (w : ℂ × ℂ) (hz : w.1 ∈ (d).chart.target)
    (ha : w.2 ∈ (d).chart.target) (hz0 : w.1 ≠ 0)
    (L : Spec (CommRingCat.of ℂ) ⟶
      (divisorInnerOpen C σ hSmooth p ((T).basicOpen v)).toScheme)
    (hL : L ≫ (divisorInnerOpen C σ hSmooth p ((T).basicOpen v)).ι =
      productPoint C σ hSmooth p w)
    (Q : Spec (CommRingCat.of ℂ) ⟶
      (originalGlobalDivisorInnerOpen C σ hSmooth p ((T).basicOpen v) ⊓
        originalGlobalDivisorOuterOpen C σ p).toScheme)
    (hQ : Q ≫ (originalGlobalDivisorInnerOpen C σ hSmooth p ((T).basicOpen v) ⊓
        originalGlobalDivisorOuterOpen C σ p).ι =
      originalDivisorPairPoint C σ (originalChartPoint C σ hSmooth p w.1)
        (originalChartPoint C σ hSmooth p w.2)) :
    originalGlobalDivisorTransitionValue C σ hSmooth p ((T).basicOpen v) τ hτ Q =
      (w.1 - w.2) / w.1 := by
  let W := (T).basicOpen v
  let U := originalGlobalDivisorInnerOpen C σ hSmooth p W
  let V : (Y).Opens := U ⊓ originalGlobalDivisorOuterOpen C σ p
  let φ : Γ(Y, V) →+* ℂ :=
    (V.topIso.inv ≫ Q.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
  let LW : Spec (CommRingCat.of ℂ) ⟶ W.toScheme :=
    L ≫ divisorMovingMap C σ hSmooth p W
  have hLW : LW ≫ W.ι = productPoint C σ hSmooth p w := by
    dsimp only [LW]
    rw [Category.assoc, divisorMovingMap_ι]
    exact hL
  have h0 : (0 : ℂ) ∈ (d).chart.target := by
    rw [← (d).map_center]
    exact (d).chart.map_source (d).mem_source
  have hm := originalGlobalMovingFrame_pointEvaluation C σ hSmooth p
    b v τ hι w.1 w.2 V inf_le_left Q hQ LW hLW hz ha
  have hf := originalGlobalFixedFrame_pointEvaluation C σ hSmooth p
    b v τ hτ hι w.1 w.2 V inf_le_left Q hQ h0 hz
  have hk := congrArg φ
    (originalGlobalDivisorCoordinate_mul_fixedEquation C σ hSmooth p W τ hτ)
  rw [map_mul, hm, hf] at hk
  exact (eq_div_iff hz0).2 hk

/-- The same normalized logarithm gives the literal original global-family
transition, with the actual ratio orientation retained. -/
theorem originalGlobalDivisorTransitionValue_eq_exp
    (b : Γ(T, ⊤)) (v : Γ(T, (T).basicOpen b))
    (τ : Γ((I).toModules, (T).basicOpen v))
    (hτ : Scheme.Modules.IsFrameOn τ ((T).basicOpen v))
    (hι : (I).toModulesι.app ((T).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (r : ℝ) (hr : 0 < r) (hsub : ball (0 : ℂ) r ⊆ (d).chart.target)
    (a z : ℂ) (ha : ‖a‖ < r / 4) (hz : r / 2 < ‖z‖) (hzr : ‖z‖ < r)
    (L : Spec (CommRingCat.of ℂ) ⟶
      (divisorInnerOpen C σ hSmooth p ((T).basicOpen v)).toScheme)
    (hL : L ≫ (divisorInnerOpen C σ hSmooth p ((T).basicOpen v)).ι =
      productPoint C σ hSmooth p (z, a))
    (Q : Spec (CommRingCat.of ℂ) ⟶
      (originalGlobalDivisorInnerOpen C σ hSmooth p ((T).basicOpen v) ⊓
        originalGlobalDivisorOuterOpen C σ p).toScheme)
    (hQ : Q ≫ (originalGlobalDivisorInnerOpen C σ hSmooth p ((T).basicOpen v) ⊓
        originalGlobalDivisorOuterOpen C σ p).ι =
      originalDivisorPairPoint C σ (originalChartPoint C σ hSmooth p z)
        (originalChartPoint C σ hSmooth p a)) :
    originalGlobalDivisorTransitionValue C σ hSmooth p ((T).basicOpen v) τ hτ Q =
      Complex.exp (((2 : ℂ) * Real.pi * Complex.I) * divisorLogCocycle a z) := by
  have hzt : z ∈ (d).chart.target := hsub (by
    simpa only [mem_ball, dist_zero_right] using hzr)
  have hat : a ∈ (d).chart.target := hsub (by
    simp only [mem_ball, dist_zero_right]
    linarith)
  have hz0 : z ≠ 0 := by
    intro he
    simp only [he, norm_zero] at hz
    linarith
  exact (originalGlobalDivisorTransitionValue_eq_ratio C σ hSmooth p
    b v τ hτ hι (z, a) hzt hat hz0 L hL Q hQ).trans
      (divisorLogCocycle_exp C σ hSmooth p r hr hsub ha hz.le).symm

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
