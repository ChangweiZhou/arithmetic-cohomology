module

public import RequestProject.Archimedean.ChartDbarSmoothGradientApproximation
public import RequestProject.Archimedean.WentworthChartRealL2Continuity
public import RequestProject.Archimedean.WentworthLogPolarL2Operator
public import RequestProject.Archimedean.WentworthLogPolarGradientL2Operator
public import RequestProject.Archimedean.WentworthPlaneWeakGradientLimit

set_option autoImplicit false

/-! The original closed complex chart graph produces genuine L2 weak partials
of its literal real logarithmic pullback. The common original smooth sequence,
its real coordinate identities, and the actual scalar/gradient transport maps
supply the weak chain rule. No weak derivative or Sobolev premise is added. -/
@[expose] public noncomputable section
open TopologicalSpace MeasureTheory Set Filter
open scoped ContDiff Distributions Topology
namespace ArithCoh.Archimedean.WentworthCollar

/-- Actual weak chain rule for an element of the independently defined closed
chart graph, on any injective measurable radial subchart bounded below. -/
theorem chartDbarClosedGraph_logPullback_exists_weak_partials
    {p : ChartL2 × ChartL2} (hp : p ∈ chartDbarClosedGraph)
    (s : Set Plane) (hs : MeasurableSet s) (hstrip : s ⊆ logPolarStrip)
    (a : ℝ) (ha : ∀ q ∈ s, a ≤ q.1) :
    ∃ GX GY : Lp ℝ 2 (volume.restrict s),
      (∀ (φ : Plane → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
        (∫ q in s, GX q * φ q) =
          -(∫ q in s, logPullback (chartPlaneReal p.1) q * dx φ q)) ∧
      (∀ (φ : Plane → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
        (∫ q in s, GY q * φ q) =
          -(∫ q in s, logPullback (chartPlaneReal p.1) q * dy φ q)) := by
  obtain ⟨f, gx, gy, hu, _, hx, hy⟩ :=
    chartDbarClosedGraph_exists_joint_smooth_gradient_approximation hp
  let F : ℕ → Plane → ℝ := fun n => logPullback (chartTestPlaneReal (f n))
  have hF (n : ℕ) : ContDiff ℝ ∞ (F n) :=
    (chartTestPlaneReal_contDiff (f n)).comp (contDiff_logPolar ∞)
  let U : Lp ℝ 2 (volume.restrict s) :=
    logPullbackL2 s hs hstrip a ha (chartPlaneRealL2 p.1)
  let Un : ℕ → Lp ℝ 2 (volume.restrict s) := fun n =>
    logPullbackL2 s hs hstrip a ha (chartPlaneRealL2 (chartTestL2 (f n)))
  let G : Lp ℝ 2 (volume.restrict s) × Lp ℝ 2 (volume.restrict s) :=
    logGradientL2 s hs hstrip (chartPlaneRealL2 gx, chartPlaneRealL2 gy)
  let Gn : ℕ → Lp ℝ 2 (volume.restrict s) × Lp ℝ 2 (volume.restrict s) := fun n =>
    logGradientL2 s hs hstrip
      (chartPlaneRealL2 (chartDirectionalL2 1 (f n)),
        chartPlaneRealL2 (chartDirectionalL2 Complex.I (f n)))
  have hUn : Tendsto Un atTop (𝓝 U) :=
    tendsto_logPullbackL2 s hs hstrip a ha (tendsto_chartPlaneRealL2 hu)
  have hGn : Tendsto Gn atTop (𝓝 G) :=
    (continuous_logGradientL2 s hs hstrip).continuousAt.tendsto.comp
      ((tendsto_chartPlaneRealL2 hx).prodMk_nhds (tendsto_chartPlaneRealL2 hy))
  have huRep (n : ℕ) : Un n =ᵐ[volume.restrict s] F n :=
    (coeFn_logPullbackL2 s hs hstrip a ha _).trans
      (logPullback_ae_eq s hs hstrip (chartPlaneRealL2_test_ae (f n)))
  have huLimit : U =ᵐ[volume.restrict s] logPullback (chartPlaneReal p.1) :=
    (coeFn_logPullbackL2 s hs hstrip a ha _).trans
      (logPullback_ae_eq s hs hstrip (coeFn_chartPlaneRealL2 p.1))
  have hxRep (n : ℕ) :
      (fun q => chartPlaneRealL2 (chartDirectionalL2 1 (f n)) (logPolar q))
        =ᵐ[volume.restrict s] fun q => dx (chartTestPlaneReal (f n)) (logPolar q) := by
    have h := chartPlaneRealL2_test_ae (chartDirectional ⊤ 1 (f n))
    rw [chartTestPlaneReal_dx] at h
    exact logPullback_ae_eq s hs hstrip h
  have hyRep (n : ℕ) :
      (fun q => chartPlaneRealL2 (chartDirectionalL2 Complex.I (f n)) (logPolar q))
        =ᵐ[volume.restrict s] fun q => dy (chartTestPlaneReal (f n)) (logPolar q) := by
    have h := chartPlaneRealL2_test_ae (chartDirectional ⊤ Complex.I (f n))
    rw [chartTestPlaneReal_dy] at h
    exact logPullback_ae_eq s hs hstrip h
  have hGx (n : ℕ) : (Gn n).1 =ᵐ[volume.restrict s] dx (F n) := by
    filter_upwards [coeFn_logGradientL2_normal s hs hstrip
        (chartPlaneRealL2 (chartDirectionalL2 1 (f n)),
          chartPlaneRealL2 (chartDirectionalL2 Complex.I (f n))),
      hxRep n, hyRep n] with q hq hqx hqy
    change (Gn n).1 q = dx (F n) q
    rw [hq]
    simpa only [logGradientNormal, hqx, hqy] using
      congrFun (logGradient_of_smooth
        ((chartTestPlaneReal_contDiff (f n)).differentiable (by simp))).1 q
  have hGy (n : ℕ) : (Gn n).2 =ᵐ[volume.restrict s] dy (F n) := by
    filter_upwards [coeFn_logGradientL2_angular s hs hstrip
        (chartPlaneRealL2 (chartDirectionalL2 1 (f n)),
          chartPlaneRealL2 (chartDirectionalL2 Complex.I (f n))),
      hxRep n, hyRep n] with q hq hqx hqy
    change (Gn n).2 q = dy (F n) q
    rw [hq]
    simpa only [logGradientAngular, hqx, hqy] using
      congrFun (logGradient_of_smooth
        ((chartTestPlaneReal_contDiff (f n)).differentiable (by simp))).2 q
  refine ⟨G.1, G.2, ?_, ?_⟩
  · intro φ hφ hC hS
    have hw := plane_weak_directional_of_smooth_L2_limit s (1, 0) F hF
      Un (fun n => (Gn n).1) U G.1 huRep hGx hUn hGn.fst_nhds φ hφ hC hS
    calc
      (∫ q in s, G.1 q * φ q) = -(∫ q in s, U q * dx φ q) := hw
      _ = _ := congrArg Neg.neg (integral_congr_ae
        (huLimit.mono (fun q hq => congrArg (fun z : ℝ => z * dx φ q) hq)))
  · intro φ hφ hC hS
    have hw := plane_weak_directional_of_smooth_L2_limit s (0, 1) F hF
      Un (fun n => (Gn n).2) U G.2 huRep hGy hUn hGn.snd_nhds φ hφ hC hS
    calc
      (∫ q in s, G.2 q * φ q) = -(∫ q in s, U q * dy φ q) := hw
      _ = _ := congrArg Neg.neg (integral_congr_ae
        (huLimit.mono (fun q hq => congrArg (fun z : ℝ => z * dy φ q) hq)))

end ArithCoh.Archimedean.WentworthCollar
end
