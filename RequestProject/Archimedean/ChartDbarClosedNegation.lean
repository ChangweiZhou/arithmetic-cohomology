module

public import RequestProject.Archimedean.ChartDbarSmoothGradientApproximation
public import Mathlib.MeasureTheory.Measure.Haar.Unique

set_option autoImplicit false

/-! The actual closed complex chart graph is invariant under z ↦ -z,
with the correct sign on dbar. This supplies the complementary angular
chart for the logarithmic weak-coordinate theorem; it is not an assumed
rotation invariance of a model Sobolev space. -/
@[expose] public noncomputable section
open TopologicalSpace MeasureTheory Set Filter
open scoped ContDiff Distributions Topology
namespace ArithCoh.Archimedean

/-- The literal compact smooth test pulled back by complex negation. -/
def chartNegTest (f : 𝓓((⊤ : Opens ℂ), ℂ)) : 𝓓((⊤ : Opens ℂ), ℂ) where
  toFun z := f (-z)
  contDiff' := f.contDiff.comp contDiff_neg
  hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.neg ℂ)
  tsupport_subset' := subset_univ _

@[simp] theorem chartNegTest_apply (f : 𝓓((⊤ : Opens ℂ), ℂ)) (z : ℂ) :
    chartNegTest f z = f (-z) := rfl

theorem chartNegTest_directional (f : 𝓓((⊤ : Opens ℂ), ℂ)) (v z : ℂ) :
    chartDirectional ⊤ v (chartNegTest f) z =
      -chartDirectional ⊤ v f (-z) := by
  have hd := ((f.contDiff.differentiable (by simp)).differentiableAt
    (x := -z)).hasFDerivAt.comp z ((hasFDerivAt_id z).neg)
  change fderiv ℝ ((f : ℂ → ℂ) ∘ (Neg.neg : ℂ → ℂ)) z v =
    -fderiv ℝ f (-z) v
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.id_apply, map_neg]

/-- The sign is derived from the original real differential normalization. -/
theorem chartDbar_negTest (f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    chartDbar ⊤ (chartNegTest f) = -chartNegTest (chartDbar ⊤ f) := by
  ext z
  rw [chartDbar_eq_directional]
  change (2 : ℂ)⁻¹ * (chartDirectional ⊤ 1 (chartNegTest f) z +
    Complex.I * chartDirectional ⊤ Complex.I (chartNegTest f) z) =
      -((2 : ℂ)⁻¹ * (chartDirectional ⊤ 1 f (-z) +
        Complex.I * chartDirectional ⊤ Complex.I f (-z)))
  rw [chartNegTest_directional, chartNegTest_directional]
  ring

/-- The actual area-preserving argument-negation L2 isometry. -/
def chartNegL2 : ChartL2 →ₗᵢ[ℂ] ChartL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (Neg.neg : ℂ → ℂ)
    (Measure.measurePreserving_neg (volume : Measure ℂ))

theorem chartNegL2_ae (u : ChartL2) :
    chartNegL2 u =ᵐ[volume] fun z => u (-z) :=
  Lp.coeFn_compMeasurePreserving u
    (Measure.measurePreserving_neg (volume : Measure ℂ))

theorem chartNegL2_test (f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    chartNegL2 (chartTestL2 f) = chartTestL2 (chartNegTest f) := by
  apply Lp.ext
  filter_upwards [chartNegL2_ae (chartTestL2 f),
    (Measure.measurePreserving_neg (volume : Measure ℂ)).quasiMeasurePreserving.ae
      (coeFn_chartTestL2 f), coeFn_chartTestL2 (chartNegTest f)] with z h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

/-- The original graph closure itself, with its actual dbar coordinate,
is invariant under the complementary-chart rotation by pi. -/
theorem chartDbarClosedGraph_negation {p : ChartL2 × ChartL2}
    (hp : p ∈ chartDbarClosedGraph) :
    (chartNegL2 p.1, -chartNegL2 p.2) ∈ chartDbarClosedGraph := by
  obtain ⟨f, gx, gy, hu, hd, _, _⟩ :=
    chartDbarClosedGraph_exists_joint_smooth_gradient_approximation hp
  have hval : Tendsto (fun n => chartTestL2 (chartNegTest (f n))) atTop
      (𝓝 (chartNegL2 p.1)) := by
    simpa only [chartNegL2_test] using chartNegL2.continuous.continuousAt.tendsto.comp hu
  have hder : Tendsto (fun n => chartTestL2 (chartDbar ⊤ (chartNegTest (f n))))
      atTop (𝓝 (-chartNegL2 p.2)) := by
    have h := (chartNegL2.continuous.continuousAt.tendsto.comp hd).neg
    convert h using 1
    funext n
    rw [chartDbar_negTest]
    change (chartTestL2Linear ⊤) (-chartNegTest (chartDbar ⊤ (f n))) = _
    rw [map_neg]
    exact congrArg Neg.neg (chartNegL2_test (chartDbar ⊤ (f n))).symm
  apply (LinearMap.range chartDbarTestGraph).isClosed_topologicalClosure.mem_of_tendsto
    (hval.prodMk_nhds hder)
  exact Eventually.of_forall fun n =>
    (LinearMap.range chartDbarTestGraph).le_topologicalClosure
      (LinearMap.mem_range_self chartDbarTestGraph (chartNegTest (f n)))

end ArithCoh.Archimedean
end
