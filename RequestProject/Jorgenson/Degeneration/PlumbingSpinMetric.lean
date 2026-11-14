module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinAtlasMetric
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinMetric
public import RequestProject.Jorgenson.Degeneration.SpinNeckMetric

/-! Intrinsic Hermitian metric on the SAME actual clutched plumbing spin
line, induced by the SAME original grafted metric. The original bundle
coordinate maps preserve its norm and its central-neck metric is exactly
the previously constructed hyperbolic spin model metric. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))

def plumbingSpinFrameMetric (i : S.ι ⊕ Unit) (z : ℂ) : ℝ :=
  spinFrameMetric (S := plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
    (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A) i z

theorem plumbingSpinFrameMetric_positive (i : S.ι ⊕ Unit) {z : ℂ}
    (hz : z ∈ (differentialChart B τ S i).target) :
    0 < plumbingSpinFrameMetric B τ S hcharts hfirst hsecond A i z :=
  spinFrameMetric_positive (S := plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
    (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A) i hz

theorem plumbingSpinFrameMetric_smooth (i : S.ι ⊕ Unit) :
    ContDiffOn ℝ ∞ (plumbingSpinFrameMetric B τ S hcharts hfirst hsecond A i)
      (differentialChart B τ S i).target :=
  spinFrameMetric_smooth (S := plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
    (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A) i

theorem plumbingSpinFrameMetric_neck {z : ℂ} (hz : z ∈ τ.neck) :
    plumbingSpinFrameMetric B τ S hcharts hfirst hsecond A (.inr ()) z =
      1 / Real.sqrt (neckDensity τ (A.weight ⟨B.first,hfirst⟩) (A.weight ⟨B.second,hsecond⟩) z) := by
  unfold plumbingSpinFrameMetric spinFrameMetric
  rw [plumbingSpinAtlasMetric_neck_weight B τ S hcharts hfirst hsecond A hz]

theorem plumbingSpinBundle_norm_invariant (P : SpinAtlas S) (e₁ e₂ : S.ι)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (i j : S.ι ⊕ Unit) (p : Fiber B τ)
    (hp : p ∈ (differentialChart B τ S i).source ∩ (differentialChart B τ S j).source) (v : ℂ) :
    plumbingSpinFrameMetric B τ S hcharts hfirst hsecond A j (differentialChart B τ S j p) *
      ‖(plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).coordChange i j p v‖ ^ 2 =
    plumbingSpinFrameMetric B τ S hcharts hfirst hsecond A i (differentialChart B τ S i p) * ‖v‖ ^ 2 := by
  rw [plumbingSpinAtlas_actual_transition B τ S P e₁ e₂ he₁ he₂ hcharts]
  exact spinPointNorm_invariant (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A) i j p hp v

theorem plumbingSpinFrameMetric_central_model {z : ℂ} (hz : z ∈ τ.neck)
    (h₁ : ‖z‖ ≤ (1 / 4 : ℝ)) (h₂ : ‖neckSwap τ z‖ ≤ (1 / 4 : ℝ)) :
    plumbingSpinFrameMetric B τ S hcharts hfirst hsecond A (.inr ()) z =
      Spin.neckFrameMetric τ z := by
  have ht : z ∈ (differentialChart B τ S (.inr ())).target := by
    simpa only [differentialChart,liftedChart,OpenPartialHomeomorph.lift_openEmbedding_target,
      neckDifferentialAtlas,Opens.openPartialHomeomorphSubtypeCoe_target] using hz
  have hp := plumbingSpinFrameMetric_positive B τ S hcharts hfirst hsecond A (.inr ()) ht
  have hq := Spin.neckFrameMetric_pos τ hz
  apply (sq_eq_sq₀ hp.le hq.le).mp
  apply mul_right_cancel₀ (neckModelDensity_pos τ hz).ne'
  have hh := spinFrameMetric_square (S := plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
    (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A) (.inr ()) ht
  rw [plumbingSpinAtlasMetric_neck_weight B τ S hcharts hfirst hsecond A hz,
    neckDensity_central τ _ _ hz h₁ h₂] at hh
  exact hh.trans (Spin.neckFrameMetric_square τ hz).symm

end ArithCoh.Jorgenson.Degeneration.Plumbing
