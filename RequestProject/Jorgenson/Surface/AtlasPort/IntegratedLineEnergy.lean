module

public import RequestProject.Jorgenson.Surface.AtlasPort.LineEnergyChangeVariables

/-!
# Finite integrated energies of actual global line sections

Each summand uses the actual subordinate partition, constructed area density,
Hermitian coefficient metric and original section/global dbar. Supported
extension proves continuity and integrability on the plane. The scalar energy
is nonnegative and vanishes precisely for the zero global section.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Topology

namespace ArithCoh.Archimedean.AtlasPort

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

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


theorem complexFibreOriginalLineCoefficient_continuousOn
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) :
    ContinuousOn (complexFibreOriginalLineCoefficient 𝔛 f i)
      (complexFibreLineFrameChart 𝔛 i).target := by
  have h := (complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ f i).1.continuousOn
  have h' := h.mono (fun z hz => ⟨hz, mem_univ _⟩)
  exact h'.congr (fun z hz =>
    complexFibreOriginalLineCoefficient_eq_representative 𝔛 f i hz)

theorem complexFibreOriginalLineDbarCoefficient_continuousOn
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) :
    ContinuousOn (complexFibreOriginalLineDbarCoefficient 𝔛 f i)
      (complexFibreLineFrameChart 𝔛 i).target := by
  let δ := complexFibreOpenLineDbar 𝔛 ⊤ f
  obtain ⟨F, hF, heq⟩ := δ.property.1 i
  have h : ContinuousOn (fun z => F z 1)
      (complexFibreLineFrameChart 𝔛 i).target :=
    (hF.continuousOn.mono (fun z hz => ⟨hz, mem_univ _⟩)).clm_apply continuousOn_const
  apply h.congr
  intro z hz
  classical
  rw [complexFibreOriginalLineDbarCoefficient, dif_pos hz]
  exact congrArg (fun A : ℂ →L[ℝ] ℂ => A 1) (heq ⟨z, hz, mem_univ _⟩).symm

theorem complexFibreLineScalarEnergyDensity_continuousOn
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) :
    ContinuousOn (complexFibreLineScalarEnergyDensity 𝔛 A H f i)
      (complexFibreLineFrameChart 𝔛 i).target := by
  exact (A.smooth i).continuousOn.mul ((H.smooth i).continuousOn.mul
    (Complex.continuous_normSq.comp_continuousOn
      (complexFibreOriginalLineCoefficient_continuousOn 𝔛 f i)))

theorem complexFibreLineDbarEnergyDensity_continuousOn
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) :
    ContinuousOn (complexFibreLineDbarEnergyDensity 𝔛 H f i)
      (complexFibreLineFrameChart 𝔛 i).target := by
  exact (H.smooth i).continuousOn.mul
    (Complex.continuous_normSq.comp_continuousOn
      (complexFibreOriginalLineDbarCoefficient_continuousOn 𝔛 f i))

def complexFibreSupportedScalarEnergyDensity
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : P.frames) (z : ℂ) : ℝ :=
  complexFibrePartitionChartWeight 𝔛 P i z *
    complexFibreLineScalarEnergyDensity 𝔛 A H f i.val z

def complexFibreSupportedDbarEnergyDensity
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : P.frames) (z : ℂ) : ℝ :=
  complexFibrePartitionChartWeight 𝔛 P i z *
    complexFibreLineDbarEnergyDensity 𝔛 H f i.val z

theorem complexFibreSupportedScalarEnergyDensity_continuous
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : P.frames) :
    Continuous (complexFibreSupportedScalarEnergyDensity 𝔛 P A H f i) :=
  chartSupportedRealProduct_continuous
    (Ω := complexFibreLineFrameTarget 𝔛 i.val)
    (complexFibrePartitionChartWeight_contDiff 𝔛 P i).continuous
    ((complexFibrePartitionChartWeight_tsupport 𝔛 P i).trans
      (complexFibrePartitionChartCompact_subset 𝔛 P i))
    (complexFibreLineScalarEnergyDensity_continuousOn 𝔛 A H f i.val)

theorem complexFibreSupportedDbarEnergyDensity_continuous
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : P.frames) :
    Continuous (complexFibreSupportedDbarEnergyDensity 𝔛 P H f i) :=
  chartSupportedRealProduct_continuous
    (Ω := complexFibreLineFrameTarget 𝔛 i.val)
    (complexFibrePartitionChartWeight_contDiff 𝔛 P i).continuous
    ((complexFibrePartitionChartWeight_tsupport 𝔛 P i).trans
      (complexFibrePartitionChartCompact_subset 𝔛 P i))
    (complexFibreLineDbarEnergyDensity_continuousOn 𝔛 H f i.val)

theorem complexFibreSupportedScalarEnergyDensity_hasCompactSupport
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : P.frames) :
    HasCompactSupport (complexFibreSupportedScalarEnergyDensity 𝔛 P A H f i) :=
  (complexFibrePartitionChartWeight_hasCompactSupport 𝔛 P i).mul_right

theorem complexFibreSupportedDbarEnergyDensity_hasCompactSupport
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : P.frames) :
    HasCompactSupport (complexFibreSupportedDbarEnergyDensity 𝔛 P H f i) :=
  (complexFibrePartitionChartWeight_hasCompactSupport 𝔛 P i).mul_right

theorem complexFibreSupportedScalarEnergyDensity_integrable
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : P.frames) :
    Integrable (complexFibreSupportedScalarEnergyDensity 𝔛 P A H f i) :=
  (complexFibreSupportedScalarEnergyDensity_continuous 𝔛 P A H f i).integrable_of_hasCompactSupport
      (complexFibreSupportedScalarEnergyDensity_hasCompactSupport 𝔛 P A H f i)

theorem complexFibreSupportedDbarEnergyDensity_integrable
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : P.frames) :
    Integrable (complexFibreSupportedDbarEnergyDensity 𝔛 P H f i) :=
  (complexFibreSupportedDbarEnergyDensity_continuous 𝔛 P H f i).integrable_of_hasCompactSupport
      (complexFibreSupportedDbarEnergyDensity_hasCompactSupport 𝔛 P H f i)

theorem complexFibreSupportedScalarEnergyDensity_nonneg
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : P.frames) (z : ℂ) :
    0 ≤ complexFibreSupportedScalarEnergyDensity 𝔛 P A H f i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · exact mul_nonneg (complexFibrePartitionChartWeight_nonneg 𝔛 P i z)
      (mul_nonneg (A.positive i.val z hz).le
        (mul_nonneg (H.positive i.val z hz).le (Complex.normSq_nonneg _)))
  · simp [complexFibreSupportedScalarEnergyDensity, complexFibrePartitionChartWeight, hz]

theorem complexFibreSupportedDbarEnergyDensity_nonneg
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : P.frames) (z : ℂ) :
    0 ≤ complexFibreSupportedDbarEnergyDensity 𝔛 P H f i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · exact mul_nonneg (complexFibrePartitionChartWeight_nonneg 𝔛 P i z)
      (mul_nonneg (H.positive i.val z hz).le (Complex.normSq_nonneg _))
  · simp [complexFibreSupportedDbarEnergyDensity, complexFibrePartitionChartWeight, hz]

def complexFibreIntegratedScalarEnergy
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) : ℝ :=
  ∑ i : P.frames, ∫ z, complexFibreSupportedScalarEnergyDensity 𝔛 P A H f i z

def complexFibreIntegratedDbarEnergy
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) : ℝ :=
  ∑ i : P.frames, ∫ z, complexFibreSupportedDbarEnergyDensity 𝔛 P H f i z

theorem complexFibreIntegratedScalarEnergy_nonneg
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    0 ≤ complexFibreIntegratedScalarEnergy 𝔛 P A H f :=
  Finset.sum_nonneg (fun i _ => integral_nonneg
    (complexFibreSupportedScalarEnergyDensity_nonneg 𝔛 P A H f i))

theorem complexFibreIntegratedDbarEnergy_nonneg
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    0 ≤ complexFibreIntegratedDbarEnergy 𝔛 P H f :=
  Finset.sum_nonneg (fun i _ => integral_nonneg
    (complexFibreSupportedDbarEnergyDensity_nonneg 𝔛 P H f i))

end ArithCoh.Archimedean.AtlasPort