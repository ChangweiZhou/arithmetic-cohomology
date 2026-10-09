module

public import RequestProject.Archimedean.ChartL2
public import RequestProject.Archimedean.ChartDbarAdjoint
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# Closability of the actual flat chart dbar

The original compactly supported smooth test functions are dense in complex
L2. The proved integration-by-parts adjoint identity then forces a derivative
limit to vanish whenever the original functions converge to zero. The closed
graph is the closure of the literal test-function graph, not a supplied operator.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Distributions ContDiff Topology

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

theorem chartTestL2_add (f g : 𝓓(Ω, ℂ)) :
    chartTestL2 (f + g) = chartTestL2 f + chartTestL2 g := by
  apply Lp.ext
  filter_upwards [coeFn_chartTestL2 (f + g), coeFn_chartTestL2 f, coeFn_chartTestL2 g,
    Lp.coeFn_add (chartTestL2 f) (chartTestL2 g)] with z h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3]
  rfl

theorem chartTestL2_smul (c : ℂ) (f : 𝓓(Ω, ℂ)) :
    chartTestL2 (c • f) = c • chartTestL2 f := by
  apply Lp.ext
  filter_upwards [coeFn_chartTestL2 (c • f), coeFn_chartTestL2 f,
    Lp.coeFn_smul c (chartTestL2 f)] with z h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2]
  rfl

def chartTestL2Linear (Ω : Opens ℂ) : 𝓓(Ω, ℂ) →ₗ[ℂ] ChartL2 where
  toFun := chartTestL2
  map_add' := chartTestL2_add
  map_smul' := chartTestL2_smul

theorem chartTestL2_inner (f g : 𝓓(Ω, ℂ)) :
    inner ℂ (chartTestL2 f) (chartTestL2 g) = chartHermitianPair f g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_chartTestL2 f, coeFn_chartTestL2 g] with z hf hg
  change inner ℂ (chartTestL2 f z) (chartTestL2 g z) = star (f z) * g z
  rw [hf, hg]
  simp only [RCLike.inner_apply, Complex.star_def, mul_comm]

theorem denseRange_chartTestL2 : DenseRange (chartTestL2 (Ω := (⊤ : Opens ℂ))) := by
  apply (Lp.dense_hasCompactSupport_contDiff (F := ℂ) (μ := (volume : Measure ℂ))
    (by norm_num : (2 : ENNReal) ≠ ⊤)).mono
  rintro g ⟨f, hgf, hfc, hfs⟩
  let t : 𝓓((⊤ : Opens ℂ), ℂ) := ⟨f, hfs, hfc, subset_univ _⟩
  refine ⟨t, ?_⟩
  apply Lp.ext
  exact (coeFn_chartTestL2 t).trans hgf.symm

/-- The density argument is independent of a selected orthonormal basis. -/
theorem chartL2_eq_zero_of_test_inner {v : ChartL2}
    (hv : ∀ t : 𝓓((⊤ : Opens ℂ), ℂ), inner ℂ v (chartTestL2 t) = 0) : v = 0 := by
  have he : (fun w : ChartL2 => inner ℂ v w) = fun _ => (0 : ℂ) :=
    denseRange_chartTestL2.equalizer (by fun_prop) continuous_const (funext hv)
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (congrFun he v)

/-- The literal test-function derivative is closable in the actual L2 norm. -/
theorem chartDbar_closable {u : ℕ → 𝓓((⊤ : Opens ℂ), ℂ)} {v : ChartL2}
    (hu : Tendsto (fun k => chartTestL2 (u k)) atTop (𝓝 0))
    (hdu : Tendsto (fun k => chartTestL2 (chartDbar ⊤ (u k))) atTop (𝓝 v)) :
    v = 0 := by
  apply chartL2_eq_zero_of_test_inner
  intro t
  have hleft := hdu.inner (𝕜 := ℂ) (tendsto_const_nhds (x := chartTestL2 t))
  have hright := hu.inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := chartTestL2 (-(chartDpartial ⊤ t))))
  have he : (fun k => inner ℂ (chartTestL2 (chartDbar ⊤ (u k))) (chartTestL2 t)) =
      (fun k => inner ℂ (chartTestL2 (u k)) (chartTestL2 (-(chartDpartial ⊤ t)))) := by
    funext k
    simp only [chartTestL2_inner]
    exact chartDbar_formalAdjoint (u k) t
  rw [he] at hleft
  exact tendsto_nhds_unique hleft (by simpa only [inner_zero_left] using hright)

def chartDbarTestGraph : 𝓓((⊤ : Opens ℂ), ℂ) →ₗ[ℂ] ChartL2 × ChartL2 :=
  (chartTestL2Linear ⊤).prod ((chartTestL2Linear ⊤).comp (chartDbar ⊤).toLinearMap)

/-- Closure of the actual test graph in the product of the original two L2 spaces. -/
def chartDbarClosedGraph : Submodule ℂ (ChartL2 × ChartL2) :=
  (LinearMap.range chartDbarTestGraph).topologicalClosure

theorem chartDbarClosedGraph_weak_identity {p : ChartL2 × ChartL2}
    (hp : p ∈ chartDbarClosedGraph) (t : 𝓓((⊤ : Opens ℂ), ℂ)) :
    inner ℂ p.2 (chartTestL2 t) = inner ℂ p.1 (chartTestL2 (-(chartDpartial ⊤ t))) := by
  have hc : IsClosed {q : ChartL2 × ChartL2 |
      inner ℂ q.2 (chartTestL2 t) = inner ℂ q.1 (chartTestL2 (-(chartDpartial ⊤ t)))} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  apply (closure_minimal ?_ hc) hp
  rintro _ ⟨f, rfl⟩
  change inner ℂ (chartTestL2 (chartDbar ⊤ f)) (chartTestL2 t) =
    inner ℂ (chartTestL2 f) (chartTestL2 (-(chartDpartial ⊤ t)))
  rw [chartTestL2_inner, chartTestL2_inner]
  exact chartDbar_formalAdjoint f t

theorem chartDbarClosedGraph_zero {v : ChartL2} (hv : ((0 : ChartL2), v) ∈ chartDbarClosedGraph) :
    v = 0 := by
  apply chartL2_eq_zero_of_test_inner
  intro t
  simpa only [inner_zero_left] using chartDbarClosedGraph_weak_identity hv t

def chartDbarClosedOperator : ChartL2 →ₗ.[ℂ] ChartL2 := chartDbarClosedGraph.toLinearPMap

theorem chartDbarClosedOperator_graph : chartDbarClosedOperator.graph = chartDbarClosedGraph := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x, y⟩ hp hx
  change x = 0 at hx
  subst x
  exact chartDbarClosedGraph_zero hp

theorem chartDbarClosedOperator_isClosed : chartDbarClosedOperator.IsClosed := by
  rw [LinearPMap.IsClosed, chartDbarClosedOperator_graph]
  exact (LinearMap.range chartDbarTestGraph).isClosed_topologicalClosure

theorem chartDbarTestGraph_mem (f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    (chartTestL2 f, chartTestL2 (chartDbar ⊤ f)) ∈ chartDbarClosedGraph :=
  (LinearMap.range chartDbarTestGraph).le_topologicalClosure ⟨f, rfl⟩

theorem chartTestL2_mem_closedDomain (f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    chartTestL2 f ∈ chartDbarClosedOperator.domain := by
  have hg := chartDbarTestGraph_mem f
  rw [← chartDbarClosedOperator_graph, LinearPMap.mem_graph_iff] at hg
  obtain ⟨g, hgf, _⟩ := hg
  change (g : ChartL2) = chartTestL2 f at hgf
  rw [← hgf]
  exact g.property

theorem chartDbarClosedOperator_denseDomain : Dense (chartDbarClosedOperator.domain : Set ChartL2) := by
  apply denseRange_chartTestL2.mono
  rintro _ ⟨f, rfl⟩
  exact chartTestL2_mem_closedDomain f

theorem chartDbarClosedOperator_onTest (f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    chartDbarClosedOperator ⟨chartTestL2 f, chartTestL2_mem_closedDomain f⟩ =
      chartTestL2 (chartDbar ⊤ f) := by
  have hg := chartDbarTestGraph_mem f
  rw [← chartDbarClosedOperator_graph, LinearPMap.mem_graph_iff] at hg
  obtain ⟨g, hgf, hgδ⟩ := hg
  change (g : ChartL2) = chartTestL2 f at hgf
  have he : g = ⟨chartTestL2 f, chartTestL2_mem_closedDomain f⟩ := Subtype.ext hgf
  rw [← he]
  exact hgδ

/-- The actual closed graph is complete for its inherited product graph norm. -/
instance : CompleteSpace chartDbarClosedGraph := by
  unfold chartDbarClosedGraph
  infer_instance

def chartDbarGraphInput : chartDbarClosedGraph →L[ℂ] ChartL2 :=
  (ContinuousLinearMap.fst ℂ ChartL2 ChartL2).comp chartDbarClosedGraph.subtypeL

def chartDbarGraphDerivative : chartDbarClosedGraph →L[ℂ] ChartL2 :=
  (ContinuousLinearMap.snd ℂ ChartL2 ChartL2).comp chartDbarClosedGraph.subtypeL

theorem chartDbarGraphInput_injective : Function.Injective chartDbarGraphInput := by
  intro p q hpq
  change p.val.1 = q.val.1 at hpq
  apply Subtype.ext
  apply Prod.ext hpq
  have hd := chartDbarClosedGraph.sub_mem p.property q.property
  change (p.val.1 - q.val.1, p.val.2 - q.val.2) ∈ chartDbarClosedGraph at hd
  rw [sub_eq_zero.mpr hpq] at hd
  exact sub_eq_zero.mp (chartDbarClosedGraph_zero hd)

end ArithCoh.Archimedean
