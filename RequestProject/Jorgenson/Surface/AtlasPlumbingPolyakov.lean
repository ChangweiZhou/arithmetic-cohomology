module

public import RequestProject.Jorgenson.Surface.AtlasPlumbing
public import RequestProject.Jorgenson.Surface.AtlasScalarPolyakov
public import RequestProject.Jorgenson.Surface.AtlasPort.ForwardJorgensonLemma62Surface
public import RequestProject.Jorgenson.Degeneration.PlumbingConnected

/-!
# Polyakov's formula and Lemma 6.2 on the plumbing fibres

On `Fiber B τ` with the τ-independent finite plumbing atlas and Codex's grafted metric `A₀`
(`plumbingArea`), for every smooth weight `Φ` (`ComplexFibreSmoothWeight`):
* `plumbing_polyakov_scalar`: Polyakov's formula for the scalar Laplacian, for the conformal
  change `A₀ ↦ e^Φ A₀` (the plumbing fibre is connected as soon as the base is,
  `fiberConnected`);
* `plumbing_polyakov_curvature`: the general curvature form (no connectedness needed);
* `plumbing_lemma_6_2`: Jorgenson's Lemma 6.2 (constant rescaling `A ↦ e^d A`) for the structure
  constant `log det* Δ - log vol`; the volume is positive by `scalar_vol_pos`.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Filter
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal
open scoped ContDiff

namespace ArithCoh.Archimedean.AtlasPort

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : ArithCoh.Jorgenson.Surface.FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))

theorem plumbingLineAtlas_isScalar :
    IsScalarAtlas (plumbingLineAtlas B τ S hcharts hfirst hsecond A) :=
  scalarLineAtlas_isScalar _ _ _

theorem plumbingUnitMetric_weight (i : (plumbingLineAtlas B τ S hcharts hfirst hsecond A).ι)
    (z : ℂ) : (plumbingUnitMetric B τ S hcharts hfirst hsecond A).weight i z = 1 := rfl

/-- **Polyakov's formula for the scalar Laplacian on the plumbed surface.** -/
theorem plumbing_polyakov_scalar [PreconnectedSpace X]
    (W : ComplexFibreSmoothWeight (plumbingLineAtlas B τ S hcharts hfirst hsecond A)) :
    Real.log (complexFibreIntegratedZetaDeterminant (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (plumbingPartition B τ S hcharts hfirst hsecond A)
        (W.conformalArea (plumbingArea B τ S hcharts hfirst hsecond A) 1)
        (plumbingUnitMetric B τ S hcharts hfirst hsecond A)) -
      Real.log (plumbingZetaDeterminant B τ S hcharts hfirst hsecond A) =
      Real.log (complexFibrePartitionHeatAreaIntegral (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
          (plumbingPartition B τ S hcharts hfirst hsecond A)
          (W.conformalArea (plumbingArea B τ S hcharts hfirst hsecond A) 1)).re -
        Real.log (complexFibrePartitionHeatAreaIntegral (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
          (plumbingPartition B τ S hcharts hfirst hsecond A)
          (plumbingArea B τ S hcharts hfirst hsecond A)).re -
        (1 / (12 * Real.pi)) *
          ((complexFibreWeightedCurvatureIntegral (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
              (plumbingPartition B τ S hcharts hfirst hsecond A)
              (plumbingArea B τ S hcharts hfirst hsecond A)
              (W.charts (plumbingPartition B τ S hcharts hfirst hsecond A))).re -
            (W.weightedLaplacianIntegral (plumbingPartition B τ S hcharts hfirst hsecond A)
              (W.charts (plumbingPartition B τ S hcharts hfirst hsecond A))).re / 4) :=
  polyakov_scalar_atlas (plumbingLineAtlas_isScalar B τ S hcharts hfirst hsecond A)
    (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A)
    (plumbingUnitMetric B τ S hcharts hfirst hsecond A) (fiberConnected B τ)
    (plumbingUnitMetric_weight B τ S hcharts hfirst hsecond A) W

/-- **Lemma 6.2 on the plumbed surface**: for `A_d = e^d A₀`,
`c_{Δ,A_d} = c_{Δ,A₀} - d (ζ_{A₀}(0) + 1)` with `c = log det* Δ - log vol`. -/
theorem plumbing_lemma_6_2 [PreconnectedSpace X] (d : ℝ) :
    Lemma62Surface.structureConst (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (plumbingPartition B τ S hcharts hfirst hsecond A)
        (complexFibreSmoothAreaDensityScale (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
          (plumbingArea B τ S hcharts hfirst hsecond A) (Real.exp d) (Real.exp_pos d))
        (plumbingUnitMetric B τ S hcharts hfirst hsecond A) =
      Lemma62Surface.structureConst (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
          (plumbingPartition B τ S hcharts hfirst hsecond A)
          (plumbingArea B τ S hcharts hfirst hsecond A)
          (plumbingUnitMetric B τ S hcharts hfirst hsecond A) -
        d * (Lemma62Surface.zetaZero (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
          (plumbingPartition B τ S hcharts hfirst hsecond A)
          (plumbingArea B τ S hcharts hfirst hsecond A)
          (plumbingUnitMetric B τ S hcharts hfirst hsecond A) + 1) := by
  haveI := (fiberConnected B τ).toNonempty
  exact Lemma62Surface.lemma_6_2 _ _ _ _ d
    (scalar_vol_pos (plumbingLineAtlas_isScalar B τ S hcharts hfirst hsecond A)
      (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A)
      (plumbingUnitMetric B τ S hcharts hfirst hsecond A)
      (plumbingUnitMetric_weight B τ S hcharts hfirst hsecond A))

/-- Polyakov's formula in curvature form on the plumbed surface (no connectedness assumption):
the zero-mode term is the integrated zero-mode trace of the conformal family. -/
theorem plumbing_polyakov_curvature
    (W : ComplexFibreSmoothWeight (plumbingLineAtlas B τ S hcharts hfirst hsecond A)) :
    Real.log (complexFibreIntegratedZetaDeterminant (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (plumbingPartition B τ S hcharts hfirst hsecond A)
        (W.conformalArea (plumbingArea B τ S hcharts hfirst hsecond A) 1)
        (plumbingUnitMetric B τ S hcharts hfirst hsecond A)) -
      Real.log (plumbingZetaDeterminant B τ S hcharts hfirst hsecond A) =
      (∫ u in (0 : ℝ)..1, W.zeroModeTrace (plumbingPartition B τ S hcharts hfirst hsecond A)
          (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A) u) -
        (1 / (12 * Real.pi)) *
          ((complexFibreWeightedCurvatureIntegral (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
              (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A)
              (W.charts (plumbingPartition B τ S hcharts hfirst hsecond A))).re -
            (W.weightedLaplacianIntegral (plumbingPartition B τ S hcharts hfirst hsecond A)
              (W.charts (plumbingPartition B τ S hcharts hfirst hsecond A))).re / 4) +
        (complexFibreWeightedHeatLineLogIntegral (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
            (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A)
            (W.charts (plumbingPartition B τ S hcharts hfirst hsecond A))).re / (8 * Real.pi) :=
  W.polyakov_surface_curvature_unconditional (plumbingPartition B τ S hcharts hfirst hsecond A)
    (plumbingArea B τ S hcharts hfirst hsecond A) (plumbingUnitMetric B τ S hcharts hfirst hsecond A)

end ArithCoh.Archimedean.AtlasPort
