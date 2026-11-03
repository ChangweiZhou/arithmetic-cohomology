module

public import RequestProject.Archimedean.ChartDbarClosure
public import RequestProject.Archimedean.ChartL2CompactMultiplier
public import RequestProject.Archimedean.ChartComplementaryWirtingerCovariance

set_option autoImplicit false

/-! Compact smooth multiplication on the actual closed flat dbar graph.
The graph is the closure of the original test graph. The same original
approximating sequence, after multiplication, proves the literal Leibniz
formula in that graph. This is the localization input for removing a
nonvanishing smooth partition/frame coefficient from an original scalar. -/
@[expose] public noncomputable section
open TopologicalSpace MeasureTheory Set Filter
open scoped Distributions ContDiff Topology
namespace ArithCoh.Archimedean

/-- The pointwise product of two original compact smooth tests. -/
def chartCompactTestProduct (m f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    𝓓((⊤ : Opens ℂ), ℂ) where
  toFun z := m z * f z
  contDiff' := m.contDiff.mul f.contDiff
  hasCompactSupport' := f.hasCompactSupport.mul_left
  tsupport_subset' := subset_univ _

@[simp] theorem chartCompactTestProduct_apply
    (m f : 𝓓((⊤ : Opens ℂ), ℂ)) (z : ℂ) :
    chartCompactTestProduct m f z = m z * f z := rfl

/-- Actual bounded multiplication by the given compact smooth function. -/
def chartCompactTestMultiplier (m : 𝓓((⊤ : Opens ℂ), ℂ)) :
    ChartL2 →L[ℂ] ChartL2 :=
  chartL2CompactMultiplier (tsupport (m : ℂ → ℂ)) m.hasCompactSupport
    m m.contDiff.continuous.continuousOn

theorem chartCompactTestMultiplier_ae
    (m : 𝓓((⊤ : Opens ℂ), ℂ)) (u : ChartL2) :
    chartCompactTestMultiplier m u =ᵐ[volume] fun z => m z * u z := by
  have hind : (tsupport (m : ℂ → ℂ)).indicator (m : ℂ → ℂ) = m :=
    indicator_eq_self.mpr (subset_tsupport (m : ℂ → ℂ))
  simpa only [chartCompactTestMultiplier, hind] using
    coeFn_chartL2CompactMultiplier (tsupport (m : ℂ → ℂ)) m.hasCompactSupport
      m m.contDiff.continuous.continuousOn u

theorem chartCompactTestMultiplier_test
    (m f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    chartCompactTestMultiplier m (chartTestL2 f) =
      chartTestL2 (chartCompactTestProduct m f) := by
  apply Lp.ext
  filter_upwards [chartCompactTestMultiplier_ae m (chartTestL2 f),
    coeFn_chartTestL2 f, coeFn_chartTestL2 (chartCompactTestProduct m f)]
    with z hm hf hp
  rw [hm, hp, hf]
  rfl

/-- The literal dbar product formula in the original L2 space. -/
theorem chartCompactTestProduct_dbarL2
    (m f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    chartTestL2 (chartDbar ⊤ (chartCompactTestProduct m f)) =
      chartCompactTestMultiplier (chartDbar ⊤ m) (chartTestL2 f) +
        chartCompactTestMultiplier m (chartTestL2 (chartDbar ⊤ f)) := by
  apply Lp.ext
  filter_upwards [coeFn_chartTestL2 (chartDbar ⊤ (chartCompactTestProduct m f)),
    chartCompactTestMultiplier_ae (chartDbar ⊤ m) (chartTestL2 f),
    chartCompactTestMultiplier_ae m (chartTestL2 (chartDbar ⊤ f)),
    coeFn_chartTestL2 f, coeFn_chartTestL2 (chartDbar ⊤ f),
    Lp.coeFn_add (chartCompactTestMultiplier (chartDbar ⊤ m) (chartTestL2 f))
      (chartCompactTestMultiplier m (chartTestL2 (chartDbar ⊤ f)))]
    with z hp hdm hm hf hdf ha
  rw [hp, ha, Pi.add_apply, hdm, hm, hf, hdf]
  change localDbar (fun y => m y * f y) z =
    localDbar m z * f z + m z * localDbar f z
  exact localDbar_mul (m.contDiff.differentiable (by simp) z)
    (f.contDiff.differentiable (by simp) z)

/-- Compact multiplication preserves the original closed chart graph,
with the actual derivative coefficient produced by the Leibniz formula. -/
theorem chartDbarClosedGraph_compactTestMul
    {p : ChartL2 × ChartL2} (hp : p ∈ chartDbarClosedGraph)
    (m : 𝓓((⊤ : Opens ℂ), ℂ)) :
    (chartCompactTestMultiplier m p.1,
      chartCompactTestMultiplier (chartDbar ⊤ m) p.1 +
        chartCompactTestMultiplier m p.2) ∈ chartDbarClosedGraph := by
  change p ∈ closure (Set.range chartDbarTestGraph) at hp
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  choose f hf using hs
  have heq : s = fun n => chartDbarTestGraph (f n) :=
    funext (fun n => (hf n).symm)
  rw [heq] at hlim
  have hu : Tendsto (fun n => chartTestL2 (f n)) atTop (𝓝 p.1) := hlim.fst_nhds
  have hd : Tendsto (fun n => chartTestL2 (chartDbar ⊤ (f n))) atTop (𝓝 p.2) :=
    hlim.snd_nhds
  have hm : Tendsto
      (fun n => chartCompactTestMultiplier m (chartTestL2 (f n))) atTop
      (𝓝 (chartCompactTestMultiplier m p.1)) :=
    (chartCompactTestMultiplier m).continuous.continuousAt.tendsto.comp hu
  have hv : Tendsto (fun n => chartTestL2 (chartCompactTestProduct m (f n)))
      atTop (𝓝 (chartCompactTestMultiplier m p.1)) := by
    simpa only [chartCompactTestMultiplier_test] using hm
  have hder : Tendsto (fun n =>
      chartTestL2 (chartDbar ⊤ (chartCompactTestProduct m (f n)))) atTop
      (𝓝 (chartCompactTestMultiplier (chartDbar ⊤ m) p.1 +
        chartCompactTestMultiplier m p.2)) := by
    simpa only [chartCompactTestProduct_dbarL2] using
      ((chartCompactTestMultiplier (chartDbar ⊤ m)).continuous.continuousAt.tendsto.comp hu).add
        ((chartCompactTestMultiplier m).continuous.continuousAt.tendsto.comp hd)
  apply (LinearMap.range chartDbarTestGraph).isClosed_topologicalClosure.mem_of_tendsto
    (hv.prodMk_nhds hder)
  exact Eventually.of_forall fun n =>
    (LinearMap.range chartDbarTestGraph).le_topologicalClosure
      (LinearMap.mem_range_self chartDbarTestGraph (chartCompactTestProduct m (f n)))

end ArithCoh.Archimedean
end
