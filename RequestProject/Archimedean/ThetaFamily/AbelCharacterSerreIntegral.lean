module

public import RequestProject.Archimedean.ThetaFamily.AbelSerreSmoothClass
public import RequestProject.Archimedean.ThetaFamily.AbelCharacterLinearity
public import RequestProject.Archimedean.ComplexFibreHolomorphicOneFormFinite

/-! The original global Serre pairing on the actual glued character form,
with its literal partition integral and canonical unit correction. This is
the global analytic side of the pending integral-duality comparison. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelCharacterSerreIntegralTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The global pairing is the original oriented partition integral, with the
actual complementary coefficient and the literal smooth input. -/
theorem abelSerrePairing_smoothClass_eq_integral (L : C.X.Modules)
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) :
    complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A H
      (complexFibreOpenFormDolbeaultClass C σ hSmooth L α) t =
      ∑ i : (P).frames, ∫ z : ℂ,
        (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) *
          ((2 * Complex.I) * complexFibreOriginalFormCoefficient C σ hSmooth L α i.val z *
            t.val i.val z) := by
  rw [abelSerrePairing_smoothClass]
  unfold complexFibreHarmonicSerrePairing complexFibreSmoothMetricConjugateSerrePairing
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    have hc := congrArg (fun v : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L =>
      v.val i.val z)
      (complexFibreIntegratedHarmonicOneToComplementaryHolomorphic_rightInverse
        C σ hSmooth L P A H t)
    change complexFibreMetricConjugateFormCoefficient C σ hSmooth L H
      (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H
        (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A H t)) i.val z =
      t.val i.val z at hc
    simp only [complexFibreSupportedMetricConjugateSerreDensity,
      complementary_wedge_coefficient, hc, mul_assoc]

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "P" => complexFibreCanonicalUnitPartition C σ hSmooth
local notation "A" => complexFibreSmoothAreaDensityOfPartition C σ hSmooth O P
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- Global integral formula for the actual character class, with every
auxiliary metric choice constructed and the original glued form retained. -/
theorem abelCharacterSerrePairing_eq_integral (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (ω : Forms) :
    complexFibreIntegratedAnalyticSerrePairing C σ hSmooth O P A H
      (complexFibreOpenFormDolbeaultClass C σ hSmooth O
        (abelCharacterDolbeaultForm C σ hSmooth D p χ))
      ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm ω) =
      ∑ i : (P).frames, ∫ z : ℂ,
        (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) *
          ((2 * Complex.I) * complexFibreOriginalFormCoefficient C σ hSmooth O
            (abelCharacterDolbeaultForm C σ hSmooth D p χ) i.val z *
              ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm ω).val i.val z) := by
  let P₀ : ComplexFibreFiniteFramePartition C σ hSmooth O := P
  let A₀ : ComplexFibreSmoothAreaDensity C σ hSmooth O := A
  let H₀ : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth O := H
  let α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth O ⊤ :=
    abelCharacterDolbeaultForm C σ hSmooth D p χ
  let t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth O :=
    (complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm ω
  have h := abelSerrePairing_smoothClass_eq_integral C σ hSmooth O P₀ A₀ H₀ α t
  exact h

end ArithCoh.Archimedean.ThetaFamily
