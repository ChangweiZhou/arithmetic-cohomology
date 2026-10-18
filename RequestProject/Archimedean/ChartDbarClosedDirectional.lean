module

public import RequestProject.Archimedean.ChartDbarClosure

set_option autoImplicit false

/-!
The actual completed flat dbar graph has both literal real directional
weak derivatives in L². This is produced from the compact-test energy
identity and completeness, rather than assumed as a Sobolev identification.
It is a prerequisite for transporting the original graph into a real
weak-gradient pairing near the physical circle boundary.
-/

@[expose] public noncomputable section
open TopologicalSpace MeasureTheory Set Filter
open scoped Distributions ContDiff Topology InnerProductSpace
namespace ArithCoh.Archimedean

/-- The actual directional test derivative in the original chart L² space. -/
def chartDirectionalL2 (v : ℂ) : 𝓓((⊤ : Opens ℂ), ℂ) →ₗ[ℂ] ChartL2 :=
  (chartTestL2Linear ⊤).comp (chartDirectional ⊤ v).toLinearMap

/-- Exact normalization of the two real directional derivative norms. -/
theorem chartDirectionalL2_energy (f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    ‖chartDirectionalL2 1 f‖ ^ 2 + ‖chartDirectionalL2 Complex.I f‖ ^ 2 =
      4 * ‖chartTestL2 (chartDbar ⊤ f)‖ ^ 2 := by
  change ‖chartTestL2 (chartDirectional ⊤ 1 f)‖ ^ 2 +
    ‖chartTestL2 (chartDirectional ⊤ Complex.I f)‖ ^ 2 = _
  rw [chartTestL2_norm_sq, chartTestL2_norm_sq, chartTestL2_norm_sq]
  rw [← integral_add (integrable_test_norm_sq (chartDirectional ⊤ 1 f))
    (integrable_test_norm_sq (chartDirectional ⊤ Complex.I f))]
  exact test_localDbar_energy f

/-- Each actual coordinate derivative is controlled by twice the dbar norm. -/
theorem chartDirectionalL2_norm_le (v : ℂ) (hv : v = 1 ∨ v = Complex.I)
    (f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    ‖chartDirectionalL2 v f‖ ≤ 2 * ‖chartTestL2 (chartDbar ⊤ f)‖ := by
  have he := chartDirectionalL2_energy f
  rcases hv with rfl | rfl
  · nlinarith [norm_nonneg (chartDirectionalL2 1 f),
      norm_nonneg (chartTestL2 (chartDbar ⊤ f)),
      sq_nonneg ‖chartDirectionalL2 Complex.I f‖]
  · nlinarith [norm_nonneg (chartDirectionalL2 Complex.I f),
      norm_nonneg (chartTestL2 (chartDbar ⊤ f)),
      sq_nonneg ‖chartDirectionalL2 1 f‖]

private theorem chartDirectionalL2_cauchy (v : ℂ) (hv : v = 1 ∨ v = Complex.I)
    (f : ℕ → 𝓓((⊤ : Opens ℂ), ℂ))
    (h : CauchySeq (fun n => chartTestL2 (chartDbar ⊤ (f n)))) :
    CauchySeq (fun n => chartDirectionalL2 v (f n)) := by
  obtain ⟨a, ha, hb, ht⟩ := cauchySeq_iff_le_tendsto_0.mp h
  refine cauchySeq_iff_le_tendsto_0.mpr
    ⟨fun n => 2 * a n, fun n => mul_nonneg (by norm_num) (ha n), ?_, ?_⟩
  · intro n m N hn hm
    have hfg := chartDirectionalL2_norm_le v hv (f n - f m)
    change ‖chartDirectionalL2 v (f n - f m)‖ ≤
      2 * ‖(chartTestL2Linear ⊤) (chartDbar ⊤ (f n - f m))‖ at hfg
    simp only [map_sub] at hfg
    rw [dist_eq_norm]
    exact hfg.trans (mul_le_mul_of_nonneg_left (by
      simpa only [dist_eq_norm] using hb n m N hn hm) (by norm_num))
  · simpa only [mul_zero] using ht.const_mul 2

private theorem chartDirectionalL2_weak_limit
    (v : ℂ) (f : ℕ → 𝓓((⊤ : Opens ℂ), ℂ)) (u g : ChartL2)
    (hu : Tendsto (fun n => chartTestL2 (f n)) atTop (𝓝 u))
    (hg : Tendsto (fun n => chartDirectionalL2 v (f n)) atTop (𝓝 g)) :
    ∀ t : 𝓓((⊤ : Opens ℂ), ℂ),
      inner ℂ g (chartTestL2 t) = -inner ℂ u (chartTestL2 (chartDirectional ⊤ v t)) := by
  intro t
  have hl := hg.inner (𝕜 := ℂ) (tendsto_const_nhds (x := chartTestL2 t))
  have hr := (hu.inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := chartTestL2 (chartDirectional ⊤ v t)))).neg
  apply tendsto_nhds_unique hl
  apply hr.congr
  intro n
  change -inner ℂ (chartTestL2 (f n)) (chartTestL2 (chartDirectional ⊤ v t)) =
    inner ℂ (chartTestL2 (chartDirectional ⊤ v (f n))) (chartTestL2 t)
  rw [chartTestL2_inner, chartTestL2_inner]
  exact (chartHermitianPair_directional (f n) t v).symm

/-- Every point of the independently defined closed dbar graph has genuine
L² weak derivatives in directions 1 and i, with the exact energy identity.
No derivative field or regularity-producing premise is supplied. -/
theorem chartDbarClosedGraph_exists_weak_directionals {p : ChartL2 × ChartL2}
    (hp : p ∈ chartDbarClosedGraph) :
    ∃ gx gy : ChartL2,
      (∀ t : 𝓓((⊤ : Opens ℂ), ℂ),
        inner ℂ gx (chartTestL2 t) =
          -inner ℂ p.1 (chartTestL2 (chartDirectional ⊤ 1 t))) ∧
      (∀ t : 𝓓((⊤ : Opens ℂ), ℂ),
        inner ℂ gy (chartTestL2 t) =
          -inner ℂ p.1 (chartTestL2 (chartDirectional ⊤ Complex.I t))) ∧
      ‖gx‖ ^ 2 + ‖gy‖ ^ 2 = 4 * ‖p.2‖ ^ 2 := by
  change p ∈ closure (Set.range chartDbarTestGraph) at hp
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  choose f hf using hs
  have heq : s = fun n => chartDbarTestGraph (f n) := funext (fun n => (hf n).symm)
  rw [heq] at hlim
  have hu : Tendsto (fun n => chartTestL2 (f n)) atTop (𝓝 p.1) := hlim.fst_nhds
  have hd : Tendsto (fun n => chartTestL2 (chartDbar ⊤ (f n))) atTop (𝓝 p.2) := hlim.snd_nhds
  obtain ⟨gx, hx⟩ := cauchySeq_tendsto_of_complete
    (chartDirectionalL2_cauchy 1 (Or.inl rfl) f hd.cauchySeq)
  obtain ⟨gy, hy⟩ := cauchySeq_tendsto_of_complete
    (chartDirectionalL2_cauchy Complex.I (Or.inr rfl) f hd.cauchySeq)
  refine ⟨gx, gy, chartDirectionalL2_weak_limit 1 f p.1 gx hu hx,
    chartDirectionalL2_weak_limit Complex.I f p.1 gy hu hy, ?_⟩
  have hl := (hx.norm.pow 2).add (hy.norm.pow 2)
  have hr := (hd.norm.pow 2).const_mul 4
  apply tendsto_nhds_unique hl
  exact hr.congr (fun n => (chartDirectionalL2_energy (f n)).symm)

end ArithCoh.Archimedean
end
