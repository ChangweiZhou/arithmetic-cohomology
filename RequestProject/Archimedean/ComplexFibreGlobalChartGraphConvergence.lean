module

public import RequestProject.Archimedean.ComplexFibreGlobalChartGraphLift
public import RequestProject.Archimedean.ChartMetricEnergy

/-! Fresh fixed-compact continuity of the genuine original graph lift.
The comparison constant is constructed from the actual AH and H weights.
Convergence of the coefficient and its chart dbar in plane L2 therefore
implies convergence in the original closed graph. Fresh Lean required. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance globalChartGraphConvergencePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

theorem exists_complexFibreGlobalChartGraphTest_norm_bound
    (j : ComplexFibreLineFrameChartIndex C σ L) {S : Set ℂ}
    (hS : IsCompact S) (hsub : S ⊆ complexFibreLineFrameTarget C σ hSmooth L j) :
    ∃ B > 0, ∀ u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ),
      tsupport u ⊆ S →
      ‖complexFibreGlobalChartGraphTest C σ hSmooth L P A H j u‖ ≤
        B * (‖chartTestL2 u‖ +
          ‖chartTestL2 (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) u)‖) := by
  have hAH := (A.smooth j).continuousOn.mul (H.smooth j).continuousOn
  obtain ⟨c₀, hc₀, M₀, hcM₀, hb₀⟩ := exists_positive_chart_weight_bounds hAH
    (fun z hz => mul_pos (A.positive j z hz) (H.positive j z hz)) hS hsub
  obtain ⟨c₁, hc₁, M₁, hcM₁, hb₁⟩ := exists_positive_chart_weight_bounds
    (H.smooth j).continuousOn (H.positive j) hS hsub
  let M := max M₀ M₁
  have hM : 0 < M := (hc₀.trans_le hcM₀).trans_le (le_max_left _ _)
  refine ⟨Real.sqrt M, Real.sqrt_pos.mpr hM, ?_⟩
  intro u hu
  have he₀ := (chartWeightedNormSq_bounds hAH u (fun z hz => hb₀ z (hu hz))).2
  have he₁ := (chartWeightedNormSq_bounds (H.smooth j).continuousOn
    (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) u)
    (fun z hz => hb₁ z (hu (chartDbar_support _ u hz)))).2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [complexFibreGlobalChartGraphTest_norm_sq, mul_pow, Real.sq_sqrt hM.le]
  calc
    _ ≤ M₀ * ‖chartTestL2 u‖ ^ 2 +
        M₁ * ‖chartTestL2 (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) u)‖ ^ 2 :=
      add_le_add he₀ he₁
    _ ≤ M * (‖chartTestL2 u‖ ^ 2 +
        ‖chartTestL2 (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) u)‖ ^ 2) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hM.le
      have hn : 0 ≤ ‖chartTestL2 u‖ *
          ‖chartTestL2 (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) u)‖ := by positivity
      nlinarith

theorem tendsto_complexFibreGlobalChartGraphTest_of_planeL2
    (j : ComplexFibreLineFrameChartIndex C σ L) {S : Set ℂ}
    (hS : IsCompact S) (hsub : S ⊆ complexFibreLineFrameTarget C σ hSmooth L j)
    {ι : Type*} {l : Filter ι}
    (g : ι → 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ))
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ))
    (hg : ∀ i, tsupport (g i) ⊆ S) (hu : tsupport u ⊆ S)
    (hlim : Tendsto (fun i => chartTestL2 (g i)) l (𝓝 (chartTestL2 u)))
    (hdlim : Tendsto
      (fun i => chartTestL2 (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) (g i)))
      l (𝓝 (chartTestL2 (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) u)))) :
    Tendsto (fun i => complexFibreGlobalChartGraphTest C σ hSmooth L P A H j (g i)) l
      (𝓝 (complexFibreGlobalChartGraphTest C σ hSmooth L P A H j u)) := by
  obtain ⟨B, hB, hb⟩ := exists_complexFibreGlobalChartGraphTest_norm_bound C σ hSmooth L P A H j hS hsub
  have hsup (i : ι) : tsupport (g i - u) ⊆ S :=
    (tsupport_sub (g i) u).trans (union_subset (hg i) hu)
  have hm (v w : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ)) :
      chartTestL2 (v - w) = chartTestL2 v - chartTestL2 w :=
    (chartTestL2Linear (complexFibreLineFrameTarget C σ hSmooth L j)).map_sub v w
  have hzero := (hlim.sub (tendsto_const_nhds (x := chartTestL2 u))).norm
  have hdzero := (hdlim.sub (tendsto_const_nhds
    (x := chartTestL2 (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) u)))).norm
  simp only [sub_self, norm_zero] at hzero hdzero
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun i => norm_nonneg _) ?_
    (show Tendsto (fun i => B *
      (‖chartTestL2 (g i) - chartTestL2 u‖ +
        ‖chartTestL2 (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) (g i)) -
          chartTestL2 (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) u)‖)) l (𝓝 0) from by
      simpa only [add_zero, mul_zero] using tendsto_const_nhds.mul (hzero.add hdzero))
  intro i
  have h := hb (g i - u) (hsup i)
  simpa only [map_sub, hm] using h

end ArithCoh.Archimedean
