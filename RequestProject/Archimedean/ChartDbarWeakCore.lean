module

public import RequestProject.Archimedean.ChartDbarClosure
public import RequestProject.Archimedean.Imported.EllipticPDE.MollifierConvergence

/-!
# Complex-plane L2 mollification for the weak dbar core

The mollifiers are actual normed smooth bumps on the complex plane as a real
normed space. Their L2 convergence comes from the focused licensed upstream
Young/3ε proof. Compact support below is an almost-everywhere property of the
L2 class; an indicator representative supplies literal compact support.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Distributions ContDiff Topology Convolution

namespace ArithCoh.Archimedean

/-- The exact distributional identity already satisfied by the closed graph. -/
def ChartHasWeakDbar (u v : ChartL2) : Prop :=
  ∀ t : 𝓓((⊤ : Opens ℂ), ℂ),
    inner ℂ v (chartTestL2 t) = inner ℂ u (chartTestL2 (-(chartDpartial ⊤ t)))

theorem chartHasWeakDbar_of_closedGraph {u v : ChartL2}
    (h : (u, v) ∈ chartDbarClosedGraph) : ChartHasWeakDbar u v :=
  chartDbarClosedGraph_weak_identity h

/-- A fixed sequence of normalized smooth kernels with radius tending to zero. -/
def chartMollifier (n : ℕ) : ContDiffBump (0 : ℂ) :=
  EllipticPdes.mollifier (by norm_num : (0 : ℝ) < 1) n

/-- Convolution of the literal representative against the real probability kernel. -/
def chartMollify (n : ℕ) (f : ℂ → ℂ) : ℂ → ℂ :=
  (chartMollifier n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

theorem chartMollify_contDiff (n : ℕ) {f : ℂ → ℂ}
    (hf : MemLp f 2 (volume : Measure ℂ)) : ContDiff ℝ ∞ (chartMollify n f) :=
  EllipticPdes.contDiff_normed_convolution _ (hf.locallyIntegrable (by norm_num))

theorem chartMollify_hasCompactSupport (n : ℕ) {f : ℂ → ℂ}
    (hf : HasCompactSupport f) : HasCompactSupport (chartMollify n f) :=
  EllipticPdes.hasCompactSupport_normed_convolution _ hf

theorem chartMollify_memLp (n : ℕ) {f : ℂ → ℂ}
    (hf : MemLp f 2 (volume : Measure ℂ)) : MemLp (chartMollify n f) 2 volume := by
  refine ⟨(chartMollify_contDiff n hf).continuous.aestronglyMeasurable, ?_⟩
  exact lt_of_le_of_lt
    (EllipticPdes.Embedding.eLpNorm_convolution_le_of_integral_eq_one
      (by norm_num) (by norm_num) (fun z => (chartMollifier n).nonneg_normed z)
      ((chartMollifier n).contDiff_normed (n := 1)).continuous.aestronglyMeasurable
      (chartMollifier n).integral_normed hf.aestronglyMeasurable) hf.eLpNorm_lt_top

/-- Complex-valued L2 convergence on the complex plane, with no weak derivative assumption. -/
theorem chartMollify_tendsto_eLpNorm {f : ℂ → ℂ}
    (hf : MemLp f 2 (volume : Measure ℂ)) :
    Tendsto (fun n => eLpNorm (chartMollify n f - f) 2 volume) atTop (𝓝 0) :=
  EllipticPdes.Embedding.tendsto_eLpNorm_normed_convolution_sub
    (by norm_num) (by norm_num) hf (EllipticPdes.tendsto_rOut_mollifier _)

def chartMollifyL2 (n : ℕ) (u : ChartL2) : ChartL2 :=
  (chartMollify_memLp n (Lp.memLp u)).toLp (chartMollify n u)

theorem chartMollifyL2_tendsto (u : ChartL2) :
    Tendsto (fun n => chartMollifyL2 n u) atTop (𝓝 u) := by
  rw [tendsto_iff_edist_tendsto_0]
  have he : ∀ n, edist (chartMollifyL2 n u) u =
      eLpNorm (chartMollify n u - (u : ℂ → ℂ)) 2 volume := by
    intro n
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae
      ((chartMollify_memLp n (Lp.memLp u)).coeFn_toLp.sub (Filter.EventuallyEq.rfl))
  simp_rw [he]
  exact chartMollify_tendsto_eLpNorm (Lp.memLp u)

/-- Replace the arbitrary Lp representative by zero off its almost-everywhere compact support. -/
theorem chartL2_compactRepresentative {u : ChartL2} {K : Set ℂ} (hK : IsCompact K)
    (hu : ∀ᵐ z ∂volume, z ∉ K → u z = 0) :
    ∃ f : ℂ → ℂ, HasCompactSupport f ∧ MemLp f 2 volume ∧ f =ᵐ[volume] u := by
  refine ⟨K.indicator u, ?_, (Lp.memLp u).indicator hK.measurableSet, ?_⟩
  · exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal Set.support_indicator_subset hK.isClosed)
  · filter_upwards [hu] with z hz
    by_cases hzK : z ∈ K
    · exact indicator_of_mem hzK u
    · rw [indicator_of_notMem hzK, hz hzK]

/-- Actual compactly supported smooth mollification as a member of the chart test space. -/
def chartMollifyTest (n : ℕ) (f : ℂ → ℂ) (hf : MemLp f 2 volume)
    (hc : HasCompactSupport f) : 𝓓((⊤ : Opens ℂ), ℂ) :=
  ⟨chartMollify n f, chartMollify_contDiff n hf,
    chartMollify_hasCompactSupport n hc, subset_univ _⟩

/-- The corresponding genuine test functions converge to the original L2 class. -/
theorem chartMollifyTest_tendsto {u : ChartL2} {f : ℂ → ℂ}
    (hf : MemLp f 2 volume) (hc : HasCompactSupport f) (hfu : f =ᵐ[volume] u) :
    Tendsto (fun n => chartTestL2 (chartMollifyTest n f hf hc)) atTop (𝓝 u) := by
  rw [tendsto_iff_edist_tendsto_0]
  have he : ∀ n, edist (chartTestL2 (chartMollifyTest n f hf hc)) u =
      eLpNorm (chartMollify n f - f) 2 volume := by
    intro n
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((coeFn_chartTestL2 _).sub hfu.symm)
  simp_rw [he]
  exact chartMollify_tendsto_eLpNorm hf

end ArithCoh.Archimedean
