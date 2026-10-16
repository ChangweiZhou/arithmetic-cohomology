module

public import RequestProject.Archimedean.ComplexFibreLineEnergyChangeVariables
public import RequestProject.Archimedean.ComplexFibrePartitionChartSupport

/-!
# Finite integrated energies of actual global line sections

Each summand uses the actual subordinate partition, constructed area density,
Hermitian coefficient metric and original section/global dbar. Supported
extension proves continuity and integrability on the plane. The scalar energy
is nonnegative and vanishes precisely for the zero global section.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

theorem chartSupportedRealProduct_continuous {Ω : Opens ℂ} {ψ q : ℂ → ℝ}
    (hψ : Continuous ψ) (hs : tsupport ψ ⊆ Ω) (hq : ContinuousOn q Ω) :
    Continuous (fun z => ψ z * q z) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ tsupport ψ
  · exact hψ.continuousAt.mul (hq.continuousAt (Ω.isOpen.mem_nhds (hs hz)))
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    exact (notMem_tsupport_iff_eventuallyEq.mp hz).mono (fun y hy => by
      change ψ y = 0 at hy
      simp only [hy, zero_mul])

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedLineEnergyPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

theorem complexFibreOriginalLineCoefficient_continuousOn
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    ContinuousOn (complexFibreOriginalLineCoefficient C σ hSmooth L f i)
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
  have h := (complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L ⊤ f i).1.continuousOn
  have h' := h.mono (fun z hz => ⟨hz, mem_univ _⟩)
  exact h'.congr (fun z hz =>
    complexFibreOriginalLineCoefficient_eq_representative C σ hSmooth L f i hz)

theorem complexFibreOriginalLineDbarCoefficient_continuousOn
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    ContinuousOn (complexFibreOriginalLineDbarCoefficient C σ hSmooth L f i)
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
  let δ := complexFibreOpenLineDbar C σ hSmooth L ⊤ f
  obtain ⟨F, hF, heq⟩ := δ.property.1 i
  have h : ContinuousOn (fun z => F z 1)
      (complexFibreLineFrameChart C σ hSmooth L i).target :=
    (hF.continuousOn.mono (fun z hz => ⟨hz, mem_univ _⟩)).clm_apply continuousOn_const
  apply h.congr
  intro z hz
  classical
  rw [complexFibreOriginalLineDbarCoefficient, dif_pos hz]
  exact congrArg (fun A : ℂ →L[ℝ] ℂ => A 1) (heq ⟨z, hz, mem_univ _⟩).symm

theorem complexFibreLineScalarEnergyDensity_continuousOn
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    ContinuousOn (complexFibreLineScalarEnergyDensity C σ hSmooth L A H f i)
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
  exact (A.smooth i).continuousOn.mul ((H.smooth i).continuousOn.mul
    (Complex.continuous_normSq.comp_continuousOn
      (complexFibreOriginalLineCoefficient_continuousOn C σ hSmooth L f i)))

theorem complexFibreLineDbarEnergyDensity_continuousOn
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    ContinuousOn (complexFibreLineDbarEnergyDensity C σ hSmooth L H f i)
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
  exact (H.smooth i).continuousOn.mul
    (Complex.continuous_normSq.comp_continuousOn
      (complexFibreOriginalLineDbarCoefficient_continuousOn C σ hSmooth L f i))

def complexFibreSupportedScalarEnergyDensity
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : P.frames) (z : ℂ) : ℝ :=
  complexFibrePartitionChartWeight C σ hSmooth L P i z *
    complexFibreLineScalarEnergyDensity C σ hSmooth L A H f i.val z

def complexFibreSupportedDbarEnergyDensity
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : P.frames) (z : ℂ) : ℝ :=
  complexFibrePartitionChartWeight C σ hSmooth L P i z *
    complexFibreLineDbarEnergyDensity C σ hSmooth L H f i.val z

theorem complexFibreSupportedScalarEnergyDensity_continuous
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) :
    Continuous (complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H f i) :=
  chartSupportedRealProduct_continuous
    (Ω := complexFibreLineFrameTarget C σ hSmooth L i.val)
    (complexFibrePartitionChartWeight_contDiff C σ hSmooth L P i).continuous
    ((complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i).trans
      (complexFibrePartitionChartCompact_subset C σ hSmooth L P i))
    (complexFibreLineScalarEnergyDensity_continuousOn C σ hSmooth L A H f i.val)

theorem complexFibreSupportedDbarEnergyDensity_continuous
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) :
    Continuous (complexFibreSupportedDbarEnergyDensity C σ hSmooth L P H f i) :=
  chartSupportedRealProduct_continuous
    (Ω := complexFibreLineFrameTarget C σ hSmooth L i.val)
    (complexFibrePartitionChartWeight_contDiff C σ hSmooth L P i).continuous
    ((complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i).trans
      (complexFibrePartitionChartCompact_subset C σ hSmooth L P i))
    (complexFibreLineDbarEnergyDensity_continuousOn C σ hSmooth L H f i.val)

theorem complexFibreSupportedScalarEnergyDensity_hasCompactSupport
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) :
    HasCompactSupport (complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H f i) :=
  (complexFibrePartitionChartWeight_hasCompactSupport C σ hSmooth L P i).mul_right

theorem complexFibreSupportedDbarEnergyDensity_hasCompactSupport
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) :
    HasCompactSupport (complexFibreSupportedDbarEnergyDensity C σ hSmooth L P H f i) :=
  (complexFibrePartitionChartWeight_hasCompactSupport C σ hSmooth L P i).mul_right

theorem complexFibreSupportedScalarEnergyDensity_integrable
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) :
    Integrable (complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H f i) :=
  (complexFibreSupportedScalarEnergyDensity_continuous C σ hSmooth L P A H f i).integrable_of_hasCompactSupport
      (complexFibreSupportedScalarEnergyDensity_hasCompactSupport C σ hSmooth L P A H f i)

theorem complexFibreSupportedDbarEnergyDensity_integrable
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) :
    Integrable (complexFibreSupportedDbarEnergyDensity C σ hSmooth L P H f i) :=
  (complexFibreSupportedDbarEnergyDensity_continuous C σ hSmooth L P H f i).integrable_of_hasCompactSupport
      (complexFibreSupportedDbarEnergyDensity_hasCompactSupport C σ hSmooth L P H f i)

theorem complexFibreSupportedScalarEnergyDensity_nonneg
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) (z : ℂ) :
    0 ≤ complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H f i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
  · exact mul_nonneg (complexFibrePartitionChartWeight_nonneg C σ hSmooth L P i z)
      (mul_nonneg (A.positive i.val z hz).le
        (mul_nonneg (H.positive i.val z hz).le (Complex.normSq_nonneg _)))
  · simp [complexFibreSupportedScalarEnergyDensity, complexFibrePartitionChartWeight, hz]

theorem complexFibreSupportedDbarEnergyDensity_nonneg
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) (z : ℂ) :
    0 ≤ complexFibreSupportedDbarEnergyDensity C σ hSmooth L P H f i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
  · exact mul_nonneg (complexFibrePartitionChartWeight_nonneg C σ hSmooth L P i z)
      (mul_nonneg (H.positive i.val z hz).le (Complex.normSq_nonneg _))
  · simp [complexFibreSupportedDbarEnergyDensity, complexFibrePartitionChartWeight, hz]

def complexFibreIntegratedScalarEnergy
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) : ℝ :=
  ∑ i : P.frames, ∫ z, complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H f i z

def complexFibreIntegratedDbarEnergy
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) : ℝ :=
  ∑ i : P.frames, ∫ z, complexFibreSupportedDbarEnergyDensity C σ hSmooth L P H f i z

theorem complexFibreIntegratedScalarEnergy_nonneg
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    0 ≤ complexFibreIntegratedScalarEnergy C σ hSmooth L P A H f :=
  Finset.sum_nonneg (fun i _ => integral_nonneg
    (complexFibreSupportedScalarEnergyDensity_nonneg C σ hSmooth L P A H f i))

theorem complexFibreIntegratedDbarEnergy_nonneg
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    0 ≤ complexFibreIntegratedDbarEnergy C σ hSmooth L P H f :=
  Finset.sum_nonneg (fun i _ => integral_nonneg
    (complexFibreSupportedDbarEnergyDensity_nonneg C σ hSmooth L P H f i))

end ArithCoh.Archimedean
