module

public import RequestProject.Archimedean.ComplexFibreSupportedDensityPartition
public import RequestProject.Archimedean.ComplexFibreGlobalChartTestCoefficients
public import RequestProject.Archimedean.ComplexFibreIntegratedFormCompletion

/-! New actual supported receiving-test form pairing, 2026-10-10.
The original integrated dbar pairing collapses to its genuine H-weighted
receiving chart integral. Compact receiving support proves that the global
derivative vanishes off that chart. Fresh Lean validation is required. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance supportedChartTestFormPairingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- Single-chart formula for the genuine integrated dbar form pairing. -/
theorem complexFibreIntegratedFormPairing_globalChartTestSection_dbar
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ)) :
    complexFibreIntegratedFormPairing C σ hSmooth L P H
      (complexFibreOpenLineDbar C σ hSmooth L ⊤ f)
      (complexFibreOpenLineDbar C σ hSmooth L ⊤
        (complexFibreGlobalChartTestSection C σ hSmooth L j u)) =
      ∫ z : ℂ, (H.weight j z : ℂ) *
        star (complexFibreOriginalLineDbarCoefficient C σ hSmooth L f j z) *
        chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) u z := by
  classical
  let g := complexFibreGlobalChartTestSection C σ hSmooth L j u
  let ρ := complexFibreLineDbarPairingDensity C σ hSmooth L H f g
  have hzero : ∀ i z, z ∉ (complexFibreLineFrameChart C σ hSmooth L i).target → ρ i z = 0 := by
    intro i z hz
    simp only [ρ, complexFibreLineDbarPairingDensity, complexFibreOriginalLineDbarCoefficient,
      dif_neg hz, star_zero, mul_zero]
  have hrecv : ∀ i z, z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target →
      (complexFibreLineFrameChart C σ hSmooth L i).symm z ∉
        (complexFibreLineFrameChart C σ hSmooth L j).source → ρ i z = 0 := by
    intro i z hi hj
    dsimp only [ρ, complexFibreLineDbarPairingDensity, g]
    rw [complexFibreOriginalLineDbarCoefficient_globalChartTest_zero_off C σ hSmooth L j i u hi hj,
      mul_zero]
  have htransport : ∀ i z, z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)).source →
      ρ i z = (Complex.normSq (deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) : ℂ) *
        ρ j (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) :=
    fun i z hz => complexFibreLineDbarPairingDensity_transition C σ hSmooth L H f g i j hz
  have hint : ∀ i : P.frames, Integrable (fun z : ℂ =>
      (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) * ρ i.val z) := by
    intro i
    simpa only [complexFibreSupportedFormPairingDensity, complexFibreOriginalFormCoefficient_dbar,
      ρ, complexFibreLineDbarPairingDensity, Complex.star_def] using
      complexFibreSupportedFormPairingDensity_integrable C σ hSmooth L P H
        (complexFibreOpenLineDbar C σ hSmooth L ⊤ f)
        (complexFibreOpenLineDbar C σ hSmooth L ⊤ g) i
  have h := complexFibreSupportedDensity_partition_integral C σ hSmooth L P j ρ
    hzero hrecv htransport hint
  calc
    _ = ∫ z : ℂ, ρ j z := by
      simpa only [complexFibreIntegratedFormPairing, complexFibreSupportedFormPairingDensity,
        complexFibreOriginalFormCoefficient_dbar, ρ, complexFibreLineDbarPairingDensity,
        Complex.star_def, g] using h
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only [ρ, complexFibreLineDbarPairingDensity, g]
        rw [complexFibreOriginalLineDbarCoefficient_globalChartTest_self]

end ArithCoh.Archimedean
