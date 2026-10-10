module

public import RequestProject.Archimedean.ComplexFibreSupportedDensityPartition
public import RequestProject.Archimedean.ComplexFibreGlobalChartTestCoefficients
public import RequestProject.Archimedean.ComplexFibreIntegratedLinePairing

/-! New actual supported receiving-test pairing, 2026-10-10.
The global integrated Hermitian pairing collapses to the actual receiving
chart by its transition Jacobian and the original finite partition sum.
Fresh Lean validation is required. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance globalChartTestLinePairingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- Literal single-chart formula for the actual integrated pairing against
a supported receiving section. This is not an orthogonal-projection claim. -/
theorem complexFibreIntegratedLinePairing_supportedChartTest
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ)) :
    complexFibreIntegratedLinePairing C σ hSmooth L P A H f
      (complexFibreGlobalChartTestSection C σ hSmooth L j u) =
        ∫ z : ℂ, (A.weight j z * H.weight j z : ℝ) *
          star (complexFibreOriginalLineCoefficient C σ hSmooth L f j z) * u z := by
  classical
  let g := complexFibreGlobalChartTestSection C σ hSmooth L j u
  let ρ := complexFibreLineScalarPairingDensity C σ hSmooth L A H f g
  have hzero : ∀ i z, z ∉ (complexFibreLineFrameChart C σ hSmooth L i).target → ρ i z = 0 := by
    intro i z hz
    simp only [ρ, complexFibreLineScalarPairingDensity, complexFibreOriginalLineCoefficient,
      dif_neg hz, star_zero, mul_zero]
  have hrecv : ∀ i z, z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target →
      (complexFibreLineFrameChart C σ hSmooth L i).symm z ∉
        (complexFibreLineFrameChart C σ hSmooth L j).source → ρ i z = 0 := by
    intro i z hi hj
    dsimp only [ρ, complexFibreLineScalarPairingDensity, g]
    rw [complexFibreOriginalLineCoefficient_globalChartTest]
    unfold complexFibreChartTestCoefficient
    rw [complexFibreLineFrameCoefficient_eq_zero_off_overlap C σ hSmooth L i j z
      (fun h => hj h.2), zero_mul, mul_zero]
  have htransport : ∀ i z, z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)).source →
      ρ i z = (Complex.normSq (deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) : ℂ) *
        ρ j (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) :=
    fun i z hz => complexFibreLineScalarPairingDensity_transition C σ hSmooth L A H f g i j hz
  have hint : ∀ i : P.frames, Integrable (fun z : ℂ =>
      (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) * ρ i.val z) := by
    intro i
    simpa only [complexFibreSupportedLinePairingDensity, ρ,
      complexFibreLineScalarPairingDensity, Complex.real_smul] using
      complexFibreSupportedLinePairingDensity_integrable C σ hSmooth L P A H f g i
  have h := complexFibreSupportedDensity_partition_integral C σ hSmooth L P j ρ
    hzero hrecv htransport hint
  calc
    _ = ∫ z : ℂ, ρ j z := by
      simpa only [complexFibreIntegratedLinePairing, complexFibreSupportedLinePairingDensity,
        ρ, complexFibreLineScalarPairingDensity, Complex.real_smul, g] using h
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only [ρ, complexFibreLineScalarPairingDensity, g]
        rw [complexFibreOriginalLineCoefficient_supportedChartTest_self]

end ArithCoh.Archimedean
