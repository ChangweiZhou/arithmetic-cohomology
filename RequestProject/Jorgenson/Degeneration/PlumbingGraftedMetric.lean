module

public import RequestProject.Jorgenson.Degeneration.PlumbingMetricCompatibility
public import RequestProject.Jorgenson.Degeneration.PlumbingCoreCircle

/-! # The global grafted conformal metric on the actual plumbing fibers

The metric is constructed from one fixed background metric on the base
curve. The exact overlap tensor law is proved, rather than supplied as a
hypothesis. The core-length integral is taken in this global metric and its
actual annular chart. The geodesic identification is a separate next step.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Filter
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Degeneration.Conformal

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]

/-- Global smooth positive metric on the existing compact complex fiber. -/
def graftedMetric (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) : AtlasMetric (metricChart B τ) := by
  refine glueAtlasMetric (metricExterior_openEmbedding B τ) (neck_openEmbedding B τ)
    (restrictionChart baseMetricChart B.metricExterior B.metricExterior_nonempty)
    (fun _ : Unit => τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty)
    (exteriorAtlasMetric B A) (neckAtlasMetric B τ hfirst hsecond A)
    (metric_cover B τ) (metricChart_holomorphic B τ hfirst hsecond) ?_
  intro i u z hz
  cases u
  change A.weight i z = Complex.normSq
    (deriv (transition (metricChart B τ) (Sum.inl i) (Sum.inr ())) z) *
      neckDensity τ (A.weight ⟨B.first,hfirst⟩) (A.weight ⟨B.second,hsecond⟩)
        (transition (metricChart B τ) (Sum.inl i) (Sum.inr ()) z)
  exact metric_cross_density B τ hfirst hsecond A i hz

theorem graftedMetric_exterior_weight (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (i : BaseMetricIndex X) (z : ℂ) :
    (graftedMetric B τ hfirst hsecond A).weight (Sum.inl i) z = A.weight i z := rfl

theorem graftedMetric_neck_weight (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (z : ℂ) :
    (graftedMetric B τ hfirst hsecond A).weight (Sum.inr ()) z =
      neckDensity τ (A.weight ⟨B.first,hfirst⟩) (A.weight ⟨B.second,hsecond⟩) z := rfl

omit [IsManifold complexModel ∞ X] in
theorem coreCurve_mem_metric_chart (B : BaseCharts X) (τ : Parameter) (t : ℝ) :
    coreCurve B τ t ∈ (metricChart B τ (Sum.inr ())).source := by
  exact ⟨⟨corePoint τ t, corePoint_mem τ t⟩, Set.mem_univ _, rfl⟩

/-- The actual global core curve in the actual annular chart. -/
def coreCoordinate (B : BaseCharts X) (τ : Parameter) (t : ℝ) : ℂ :=
  metricChart B τ (Sum.inr ()) (coreCurve B τ t)

omit [IsManifold complexModel ∞ X] in
theorem coreCoordinate_eq (B : BaseCharts X) (τ : Parameter) : coreCoordinate B τ = corePoint τ := by
  funext t
  exact (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).lift_openEmbedding_apply
    (neck_openEmbedding B τ)

/-- Length of the actual core curve measured in the global glued metric.
The speed is chart-independent by `AtlasMetric.speed_invariant`. -/
def graftedCoreLength (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) : ℝ :=
  ∫ t in (0 : ℝ)..1, (graftedMetric B τ hfirst hsecond A).speed (Sum.inr ())
    (coreCoordinate B τ t) (deriv (coreCoordinate B τ) t)

theorem graftedCoreLength_exact (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) :
    graftedCoreLength B τ hfirst hsecond A = 2 * Real.pi * (Real.pi / τ.logLength) := by
  unfold graftedCoreLength
  rw [coreCoordinate_eq]
  change (∫ t in (0 : ℝ)..1, coreSpeed τ (A.weight ⟨B.first,hfirst⟩)
    (A.weight ⟨B.second,hsecond⟩) t) = _
  exact core_annular_length τ _ _

theorem graftedCoreLength_pos (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) : 0 < graftedCoreLength B τ hfirst hsecond A := by
  rw [graftedCoreLength_exact]
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (div_pos Real.pi_pos τ.logLength_pos)

/-- The global metric's actual core length is exactly the model core length. -/
theorem graftedCoreLength_ratio (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) :
    graftedCoreLength B τ hfirst hsecond A /
      (2 * Real.pi * Collar.lam (Real.pi / τ.logLength) (-τ.logLength / 2)) = 1 := by
  rw [graftedCoreLength_exact, Collar.core_lam τ.logLength_pos]
  apply div_self
  exact (mul_pos (mul_pos (by norm_num) Real.pi_pos) (div_pos Real.pi_pos τ.logLength_pos)).ne'

/-- The exact core-length ratio supplies the numeric limit in `hwolpert`.
The core-geodesic identification is still required to use its geodesic name. -/
theorem graftedCoreLength_hwolpert (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) {α : Type*} (F : Filter α) (τ : α → Parameter) :
    Tendsto (fun a => graftedCoreLength B (τ a) hfirst hsecond A /
      (2 * Real.pi * Collar.lam (Real.pi / -Real.log ‖(τ a).value‖)
        (Real.log ‖(τ a).value‖ / 2))) F (𝓝 1) := by
  have heq : (fun a => graftedCoreLength B (τ a) hfirst hsecond A /
      (2 * Real.pi * Collar.lam (Real.pi / -Real.log ‖(τ a).value‖)
        (Real.log ‖(τ a).value‖ / 2))) = fun _ => (1 : ℝ) := by
    funext a
    simpa only [Parameter.logLength, neg_neg] using graftedCoreLength_ratio B (τ a) hfirst hsecond A
  rw [heq]
  exact tendsto_const_nhds

end ArithCoh.Jorgenson.Degeneration.Plumbing
