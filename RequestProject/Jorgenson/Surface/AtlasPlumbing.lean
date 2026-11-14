module

public import RequestProject.Jorgenson.Surface.AtlasScalar
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedZetaDeterminant
public import RequestProject.Jorgenson.Degeneration.PlumbingFiniteAtlas
public import RequestProject.Jorgenson.Degeneration.PlumbingCompactness

/-!
# The spectral zeta function and determinant of a plumbed surface

Stage C of the port. Codex's plumbing fibre `Fiber B τ` (base `X` compact with a fixed
background conformal metric `A`) carries the grafted conformal metric
`graftedMetric B τ S hcharts hfirst hsecond A : AtlasMetric (metricChart B τ)`. Its charts give the
scalar line atlas `plumbingLineAtlas`; together with a finite smooth subordinate partition,
the grafted area density and the unit metric on the trivial line, the ported analytic stack
(`RequestProject/Jorgenson/Surface/AtlasPort/*`) produces, on the plumbed surface itself:
* the weak Laplacian's Hilbert eigenbasis and eigenvalues;
* the two-term heat-trace asymptotic `Θ(t) = area/(π t) - ∫log A /(24π) - ∫ log H/(8π) + O(√t)`;
* the meromorphically continued spectral zeta function, regular at `0`, with a simple pole at
  `1` of residue `area/π`;
* the zeta-regularized determinant `exp (-ζ'(0)) > 0`.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Filter
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal
open scoped ContDiff

namespace ArithCoh.Archimedean.AtlasPort

/-- For the unit metric on the trivial line the line coefficient of the heat trace vanishes. -/
theorem scalarUnitLineMetric_lineLogIntegral {M ι : Type} [TopologicalSpace M] [CompactSpace M]
    [T2Space M] (c : ι → OpenPartialHomeomorph M ℂ) (hcover : ∀ p : M, ∃ i, p ∈ (c i).source)
    (hholo : ∀ i j, transition c i j ∈ complexGroupoid)
    (P : ComplexFibreFiniteFramePartition (scalarLineAtlas c hcover hholo)) :
    complexFibrePartitionHeatLineLogIntegral (scalarLineAtlas c hcover hholo) P
      (scalarUnitLineMetric c hcover hholo) = 0 := by
  have h : ∀ z, chartHeatMetricJetLaplacian (fun _ : ℂ => (0 : ℝ)) z = 0 := by
    intro z
    simp [chartHeatMetricJetLaplacian]
  simp only [complexFibrePartitionHeatLineLogIntegral, scalarUnitLineMetric, Real.log_one, h,
    Complex.ofReal_zero, mul_zero, MeasureTheory.integral_zero, Finset.sum_const_zero]

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : ArithCoh.Jorgenson.Surface.FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))

/-- Codex's grafted conformal metric on the τ-independent finite plumbing atlas
(index `S.ι ⊕ Unit`). -/
abbrev plumbingMetric : AtlasMetric (finitePlumbingAtlas B τ S hcharts hfirst hsecond).chart :=
  finitePlumbingMetric B τ S hcharts hfirst hsecond A

/-- The scalar line atlas of the plumbing fibre on the finite plumbing charts. -/
def plumbingLineAtlas : LineAtlas (Fiber B τ) :=
  scalarLineAtlas (finitePlumbingAtlas B τ S hcharts hfirst hsecond).chart
    (plumbingMetric B τ S hcharts hfirst hsecond A).cover
    (plumbingMetric B τ S hcharts hfirst hsecond A).holomorphic

theorem plumbingLineAtlas_ι :
    (plumbingLineAtlas B τ S hcharts hfirst hsecond A).ι = (S.ι ⊕ Unit) := rfl

/-- A finite smooth partition of unity subordinate to the plumbing charts. -/
def plumbingPartition :
    ComplexFibreFiniteFramePartition (plumbingLineAtlas B τ S hcharts hfirst hsecond A) :=
  scalarFramePartition (finitePlumbingAtlas B τ S hcharts hfirst hsecond).chart
    (plumbingMetric B τ S hcharts hfirst hsecond A).cover
    (plumbingMetric B τ S hcharts hfirst hsecond A).holomorphic

/-- The grafted area density. -/
def plumbingArea :
    ComplexFibreSmoothAreaDensity (plumbingLineAtlas B τ S hcharts hfirst hsecond A) :=
  atlasMetricAreaDensity (plumbingMetric B τ S hcharts hfirst hsecond A)

/-- The unit metric on the trivial line of the plumbing fibre. -/
def plumbingUnitMetric :
    ComplexFibreSmoothLineCoefficientMetric (plumbingLineAtlas B τ S hcharts hfirst hsecond A) :=
  scalarUnitLineMetric (finitePlumbingAtlas B τ S hcharts hfirst hsecond).chart
    (plumbingMetric B τ S hcharts hfirst hsecond A).cover
    (plumbingMetric B τ S hcharts hfirst hsecond A).holomorphic


/-- The spectral zeta function of the scalar Laplacian of the grafted plumbing metric. -/
def plumbingSpectralZeta (s : ℂ) : ℂ := complexFibreIntegratedSpectralZeta (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A) s

/-- The zeta-regularized determinant of the scalar Laplacian of the grafted plumbing metric. -/
def plumbingZetaDeterminant : ℝ := complexFibreIntegratedZetaDeterminant (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A)

theorem plumbingZetaDeterminant_pos : 0 < plumbingZetaDeterminant B τ S hcharts hfirst hsecond A :=
  complexFibreIntegratedZetaDeterminant_pos (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A)

theorem plumbingZetaDeterminant_eq :
    plumbingZetaDeterminant B τ S hcharts hfirst hsecond A =
      Real.exp (-(deriv (plumbingSpectralZeta B τ S hcharts hfirst hsecond A) 0).re) := rfl

theorem plumbingZetaDeterminant_ofReal :
    (plumbingZetaDeterminant B τ S hcharts hfirst hsecond A : ℂ) =
      Complex.exp (-(deriv (plumbingSpectralZeta B τ S hcharts hfirst hsecond A) 0)) :=
  complexFibreIntegratedZetaDeterminant_ofReal (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A)

theorem plumbingSpectralZeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    plumbingSpectralZeta B τ S hcharts hfirst hsecond A s =
      ∑' i : HeatZetaBridge.PositiveIndex
          (complexFibreIntegratedResolventBasisLaplacianEigenvalue (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A)),
        (complexFibreIntegratedResolventBasisLaplacianEigenvalue (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A) i.val : ℂ) ^ (-s) :=
  complexFibreIntegratedSpectralZeta_eq_tsum (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A) hs

theorem plumbingSpectralZeta_differentiableAt_zero :
    DifferentiableAt ℂ (plumbingSpectralZeta B τ S hcharts hfirst hsecond A) 0 :=
  complexFibreIntegratedSpectralZeta_differentiable_zero (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A)

theorem plumbingSpectralZeta_pole_one :
    Tendsto (fun s : ℂ => (s - 1) * plumbingSpectralZeta B τ S hcharts hfirst hsecond A s) (𝓝[≠] 1)
      (𝓝 (((complexFibrePartitionHeatAreaIntegral (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A)).re / Real.pi : ℝ) : ℂ)) :=
  complexFibreIntegratedSpectralZeta_pole_one (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A)

/-- The weak Laplacian's eigenvalues on the plumbed surface (indexed by a Hilbert eigenbasis). -/
abbrev plumbingEigenvalue :=
  complexFibreIntegratedResolventBasisLaplacianEigenvalue (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A)

theorem plumbingEigenvalue_nonneg
    (i : ComplexFibreIntegratedResolventBasisIndex (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A)) :
    0 ≤ plumbingEigenvalue B τ S hcharts hfirst hsecond A i :=
  complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A) i

/-- Every Hilbert basis vector is a weak Laplace eigenvector on the plumbed surface. -/
theorem plumbingHilbertBasis_laplacian
    (i : ComplexFibreIntegratedResolventBasisIndex (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A)) :
    ComplexFibreIntegratedWeakLaplacianEigenvector (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A)
      (plumbingEigenvalue B τ S hcharts hfirst hsecond A i : ℂ)
      (complexFibreIntegratedResolventHilbertBasis (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A) i) :=
  complexFibreIntegratedResolventHilbertBasis_laplacian (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A) i

/-- The two-term small-time heat-trace asymptotic on the plumbed surface:
`Θ(t) = area/(π t) - (∫ Δ log A)/(24π) + O(√t)`. -/
theorem plumbing_heatTraceAsymptotic :
    ∃ T > 0, ∃ C ≥ 0, ∀ t > 0, t ≤ T →
      ‖(((∑' i : ComplexFibreIntegratedResolventBasisIndex (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A),
            Real.exp (-t * plumbingEigenvalue B τ S hcharts hfirst hsecond A i)) : ℝ) : ℂ) -
        (complexFibrePartitionHeatAreaIntegral (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) / ((Real.pi*t : ℝ) : ℂ) -
          complexFibrePartitionHeatAreaLogIntegral (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) / ((24*Real.pi : ℝ) : ℂ))‖ ≤
        C * Real.sqrt t := by
  obtain ⟨T, hT, -, C, hC, h⟩ := exists_complexFibreIntegratedHeatTraceAsymptotic (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A)
  refine ⟨T, hT, C, hC, fun t ht htT => ?_⟩
  have := h t ht htT
  have hz : complexFibrePartitionHeatLineLogIntegral (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
      (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A) = 0 :=
    scalarUnitLineMetric_lineLogIntegral _ _ _ _
  rwa [hz, zero_div, sub_zero] at this

end ArithCoh.Archimedean.AtlasPort
