module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatZeroModes
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedDbarSmoothRegularity

/-!
# The number of zero modes is independent of the partition, area density and line metric

On a `LineAtlas` `𝔛`, for any partition `P`, area density `A` and line metric `H`, the zero
modes of the AtlasPort Laplacian `∂̄*∂̄` are counted by

  `Nat.card (ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H))`
    `= finrank (harmonic kernel of the closed ∂̄ graph)`   (`…_card_harmonicKernel`)
    `= finrank (ker ∂̄ on smooth sections)`               (`harmonicKernelEquivHolomorphic`).

The last space, `complexFibreHolomorphicSections 𝔛 = ker (complexFibreOpenLineDbar 𝔛 ⊤)`,
involves neither `P`, `A` nor `H`. The identification uses the weak-to-smooth regularity
`complexFibreIntegratedGlobalGraph_exists_smooth_input` (a graph point with `D g = 0` is the
embedding of a smooth section) and injectivity of the graph input and of the form embedding.
Consequence: `zeroModeCard_metric_indep`.
-/

@[expose] public noncomputable section

open Set

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

/-- Smooth holomorphic sections: the kernel of the literal smooth `∂̄`. Metric- and
partition-free. -/
def complexFibreHolomorphicSections :
    Submodule ℂ (complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :=
  LinearMap.ker (complexFibreOpenLineDbar 𝔛 ⊤)

variable (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- Smooth sections into the closed graph, linearly. -/
def complexFibreSmoothToGlobalGraph :
    complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ →ₗ[ℂ]
      complexFibreIntegratedGlobalGraph 𝔛 P A H :=
  ((complexFibreIntegratedGlobalGraphCoordinates 𝔛 P A H).codRestrict
      (complexFibreIntegratedGlobalGraph 𝔛 P A H)
      (fun f => (LinearMap.range
        (complexFibreIntegratedGlobalGraphCoordinates 𝔛 P A H)).le_topologicalClosure
          (LinearMap.mem_range_self _ f))).comp
    (complexFibreLineEnergySectionEquiv 𝔛 P A H).symm.toLinearMap

theorem complexFibreSmoothToGlobalGraph_apply (s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreSmoothToGlobalGraph 𝔛 P A H s =
      complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H
        ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm s) := rfl

theorem complexFibreSmoothToGlobalGraph_derivative
    (s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
        (complexFibreSmoothToGlobalGraph 𝔛 P A H s) =
      complexFibreSmoothFormToL2 𝔛 P H (complexFibreOpenLineDbar 𝔛 ⊤ s) := rfl

/-- Holomorphic smooth sections into the harmonic kernel of the closed graph. -/
def complexFibreHolomorphicToHarmonic :
    complexFibreHolomorphicSections 𝔛 →ₗ[ℂ] complexFibreIntegratedHarmonicKernel 𝔛 P A H :=
  ((complexFibreSmoothToGlobalGraph 𝔛 P A H).comp
      (complexFibreHolomorphicSections 𝔛).subtype).codRestrict _ (fun s => by
    change complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
      (complexFibreSmoothToGlobalGraph 𝔛 P A H s.val) = 0
    rw [complexFibreSmoothToGlobalGraph_derivative]
    have hs : complexFibreOpenLineDbar 𝔛 ⊤ s.val = 0 := s.property
    rw [hs, map_zero])

theorem complexFibreHolomorphicToHarmonic_injective :
    Function.Injective (complexFibreHolomorphicToHarmonic 𝔛 P A H) := by
  intro s t hst
  have h := congrArg (fun u : complexFibreIntegratedHarmonicKernel 𝔛 P A H =>
    complexFibreIntegratedGlobalGraphInput 𝔛 P A H u.val) hst
  change complexFibreLineL2Embedding 𝔛 P A H
      ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm s.val) =
    complexFibreLineL2Embedding 𝔛 P A H
      ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm t.val) at h
  exact Subtype.ext ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm.injective
    (complexFibreLineL2Embedding_injective 𝔛 P A H h))

theorem complexFibreHolomorphicToHarmonic_surjective :
    Function.Surjective (complexFibreHolomorphicToHarmonic 𝔛 P A H) := by
  intro g
  have hg : complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H g.val =
      complexFibreSmoothFormToL2 𝔛 P H 0 := by
    rw [map_zero]; exact g.property
  obtain ⟨s, hs⟩ := complexFibreIntegratedGlobalGraph_exists_smooth_input 𝔛 P A H g.val 0 hg
  have hgs : complexFibreSmoothToGlobalGraph 𝔛 P A H s = g.val :=
    complexFibreIntegratedGlobalGraphInput_injective 𝔛 P A H hs
  have hhol : s ∈ complexFibreHolomorphicSections 𝔛 := by
    change complexFibreOpenLineDbar 𝔛 ⊤ s = 0
    apply complexFibreSmoothFormToL2_injective 𝔛 P H
    rw [← complexFibreSmoothToGlobalGraph_derivative 𝔛 P A H, hgs, map_zero]
    exact g.property
  exact ⟨⟨s, hhol⟩, Subtype.ext hgs⟩

/-- **The harmonic kernel of the closed `∂̄` is the space of smooth holomorphic sections.** -/
def complexFibreHarmonicKernelEquivHolomorphic :
    complexFibreHolomorphicSections 𝔛 ≃ₗ[ℂ] complexFibreIntegratedHarmonicKernel 𝔛 P A H :=
  LinearEquiv.ofBijective (complexFibreHolomorphicToHarmonic 𝔛 P A H)
    ⟨complexFibreHolomorphicToHarmonic_injective 𝔛 P A H,
      complexFibreHolomorphicToHarmonic_surjective 𝔛 P A H⟩

include P A H in
/-- Finite dimensionality, witnessed by any one choice of data `(P, A, H)`. -/
theorem complexFibreHolomorphicSections_finiteDimensional :
    FiniteDimensional ℂ (complexFibreHolomorphicSections 𝔛) := by
  letI := complexFibreIntegratedHarmonicKernel_finiteDimensional 𝔛 P A H
  exact LinearEquiv.finiteDimensional (complexFibreHarmonicKernelEquivHolomorphic 𝔛 P A H).symm

/-- **Zero modes = holomorphic sections.** -/
theorem zeroModeCard_eq_finrank_holomorphic :
    Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)) =
      Module.finrank ℂ (complexFibreHolomorphicSections 𝔛) := by
  rw [complexFibreIntegratedHeatZeroIndex_card_harmonicKernel 𝔛 P A H]
  exact (complexFibreHarmonicKernelEquivHolomorphic 𝔛 P A H).finrank_eq.symm

namespace ZeroModeInvariance

variable {𝔛}

/-- **The number of zero modes is independent of the partition, the area density and the line
metric.** -/
theorem zeroModeCard_metric_indep (P P' : ComplexFibreFiniteFramePartition 𝔛)
    (A A' : ComplexFibreSmoothAreaDensity 𝔛) (H H' : ComplexFibreSmoothLineCoefficientMetric 𝔛) :
    Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)) =
    Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P' A' H')) := by
  rw [zeroModeCard_eq_finrank_holomorphic, zeroModeCard_eq_finrank_holomorphic]

/-- `h⁰ = 0` transfers from one choice of data to any other. -/
theorem zeroModeCard_eq_zero_of (P P' : ComplexFibreFiniteFramePartition 𝔛)
    (A A' : ComplexFibreSmoothAreaDensity 𝔛) (H H' : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (h0 : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)) = 0) :
    Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P' A' H')) = 0 :=
  (zeroModeCard_metric_indep P' P A' A H' H).trans h0

end ZeroModeInvariance

end ArithCoh.Archimedean.AtlasPort
