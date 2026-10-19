import RequestProject.Archimedean.ThetaFamily.MovingDivisorGlobalForm
import RequestProject.Archimedean.ThetaFamily.SupportedChartOneFormSerre
import RequestProject.Archimedean.ThetaFamily.MovingDivisorSerreAbelPrimitive

/-! The actual global smooth logarithmic form has the original analytic
Serre coordinate given by the actual local Abel primitive. The identification
of this class with the global original divisor line remains a separate
inclusion-preserving frame and logarithmic-cocycle attachment. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Set Metric MeasureTheory
open ArithCoh.Curves
namespace ArithCoh.Archimedean.ThetaFamily
open ChosenChartProduct
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local instance movingGlobalSerrePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "P" => complexFibreCanonicalUnitPartition C σ hSmooth
local notation "A" => complexFibreSmoothAreaDensityOfPartition C σ hSmooth O P
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth

/-- On the canonical unit frame the actual unit correction has coefficient
one; hence the inverse correction preserves the original form coefficient. -/
theorem movingDivisorComplementaryCoefficient
    (η : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) (z : ℂ) :
    ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm η).val
      (complexFibreCanonicalUnitFrameChart C σ p) z =
    η.val (complexFibreCanonicalUnitFrameChart C σ p) z := by
  let i := complexFibreCanonicalUnitFrameChart C σ p
  rw [complexFibreComplementaryUnitCorrectionEquiv_symm_apply]
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target
  · have hu : complexFibreCanonicalUnitCoefficient C σ hSmooth i z = 1 :=
      complexFibreLineFrameCoefficient_self C σ hSmooth O i z hz
    rw [hu, div_one]
  · rw [η.property.2.2 i z hz, zero_div]

/-- The constructed global class is evaluated by the literal supported
oriented integral, with canonical partition, density and metric derived. -/
theorem movingDivisorGlobalForm_serrePairing_eq_integral
    (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    (q : ℂ) (hq : ‖q‖ < r / 4)
    (η : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) :
    complexFibreIntegratedAnalyticSerrePairing C σ hSmooth O P A H
      (complexFibreOpenFormDolbeaultClass C σ hSmooth O
        (movingDivisorGlobalForm C σ hSmooth p r hr hsub q hq))
      ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm η) =
    movingDivisorSerreIntegral r hr (η.val (complexFibreCanonicalUnitFrameChart C σ p)) q := by
  rw [movingDivisorGlobalForm, supportedChartOneForm_serrePairing_eq_integral]
  unfold movingDivisorSerreIntegral
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z => by
    dsimp only
    rw [movingDivisorSupportedCoefficient_apply, movingDivisorComplementaryCoefficient]
    ring)

/-- The original global Serre pairing of the constructed smooth logarithmic
class equals the normalized primitive of the actual holomorphic form. -/
theorem movingDivisorGlobalForm_serrePairing_eq_localAbelPrimitive
    (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    (q : ℂ) (hq : ‖q‖ < r / 4)
    (η : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) :
    complexFibreIntegratedAnalyticSerrePairing C σ hSmooth O P A H
      (complexFibreOpenFormDolbeaultClass C σ hSmooth O
        (movingDivisorGlobalForm C σ hSmooth p r hr hsub q hq))
      ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm η) =
    holomorphicFormLocalPrimitive C σ hSmooth η
      (complexFibreCanonicalUnitFrameChart C σ p) 0 q :=
  (movingDivisorGlobalForm_serrePairing_eq_integral C σ hSmooth p r hr hsub q hq η).trans
    (movingDivisorSerreIntegral_eq_localAbelPrimitive C σ hSmooth p r hr hsub η hq)

end ArithCoh.Archimedean.ThetaFamily
