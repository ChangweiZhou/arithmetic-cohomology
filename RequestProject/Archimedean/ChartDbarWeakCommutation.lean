module

public import RequestProject.Archimedean.ChartDbarWeakCore

/-!
# Weak dbar commutes with the actual chart mollifiers

The distributional hypothesis is the exact test-inner identity of the accepted
closed graph. Testing it against a translated smooth kernel gives the derivative
of convolution pointwise. The closed-graph converse then follows by convergence
of both L2 coordinates. No weak-derivative/core assumption is added.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Distributions ContDiff Topology Convolution

namespace ArithCoh.Archimedean

theorem chartL2_inner_test (u : ChartL2) (t : 𝓓((⊤ : Opens ℂ), ℂ)) :
    inner ℂ u (chartTestL2 t) = ∫ z, star (u z) * t z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_chartTestL2 t] with z ht
  change inner ℂ (u z) (chartTestL2 t z) = _
  rw [ht]
  simp only [RCLike.inner_apply, Complex.star_def, mul_comm]

theorem chartConj_dpartial_star (t : 𝓓((⊤ : Opens ℂ), ℂ)) (z : ℂ) :
    star ((-(chartDpartial ⊤ (chartConj ⊤ t))) z) = -localDbar t z := by
  change star (-(chartDpartial ⊤ (chartConj ⊤ t) z)) = _
  rw [chartDpartial_apply, chartConj_fderiv, chartConj_fderiv]
  simp only [star_neg, star_mul, star_sub, star_star, map_inv₀,
    Complex.star_def, Complex.conj_ofNat, Complex.conj_I,
    localDbar, dbarCoefficient_apply]
  simp only [← Complex.star_def, star_star]
  ring

/-- The exact Hermitian weak identity in its bilinear distributional form. -/
theorem ChartHasWeakDbar.integral {u v : ChartL2} (h : ChartHasWeakDbar u v)
    (t : 𝓓((⊤ : Opens ℂ), ℂ)) :
    (∫ z, v z * t z) = -(∫ z, u z * localDbar t z) := by
  have hstar : ∀ f : ℂ → ℂ, star (∫ z, f z) = ∫ z, star (f z) := by
    intro f
    simpa only [Complex.star_def] using (integral_conj (f := f)).symm
  have he := congrArg star (h (chartConj ⊤ t))
  rw [chartL2_inner_test, chartL2_inner_test, hstar, hstar] at he
  simp only [star_mul, star_star, chartConj_apply, chartConj_dpartial_star] at he
  simpa only [neg_mul, mul_neg, integral_neg, mul_comm] using he

/-- Reflect and translate a genuine test function, preserving smooth compact support. -/
def chartReflectedTest (t : 𝓓((⊤ : Opens ℂ), ℂ)) (x : ℂ) :
    𝓓((⊤ : Opens ℂ), ℂ) :=
  ⟨fun y => t (x - y), t.contDiff.comp (contDiff_const.sub contDiff_id),
    t.hasCompactSupport.comp_homeomorph (Homeomorph.subLeft x), subset_univ _⟩

theorem chartReflectedTest_dbar (t : 𝓓((⊤ : Opens ℂ), ℂ)) (x y : ℂ) :
    localDbar (chartReflectedTest t x) y = -localDbar t (x - y) := by
  have hd := (t.contDiff.differentiable (by simp) (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  unfold localDbar
  change dbarCoefficient (fderiv ℝ ((t : ℂ → ℂ) ∘ (fun z : ℂ => x - z)) y) = _
  rw [hd.fderiv]
  simp [dbarCoefficient_apply] <;> ring

/-- Kernel testing gives weak differentiation under the convolution integral. -/
theorem ChartHasWeakDbar.kernel_integral {u v : ChartL2} (h : ChartHasWeakDbar u v)
    (t : 𝓓((⊤ : Opens ℂ), ℂ)) (x : ℂ) :
    (∫ y, u y * localDbar t (x - y)) = ∫ y, v y * t (x - y) := by
  have he := h.integral (chartReflectedTest t x)
  simp only [chartReflectedTest_dbar, mul_neg, integral_neg, neg_neg] at he
  exact he.symm

/-- Differentiate a convolution with a complex smooth compactly supported kernel. -/
theorem localDbar_convolution_test (u : ChartL2)
    (t : 𝓓((⊤ : Opens ℂ), ℂ)) (x : ℂ) :
    localDbar ((u : ℂ → ℂ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] t) x =
      ∫ y, u y * localDbar t (x - y) := by
  have ht : ContDiff ℝ 1 (t : ℂ → ℂ) := t.contDiff.of_le (by simp)
  have hu := (Lp.memLp u).locallyIntegrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hint := (t.hasCompactSupport.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℂ).precompR ℂ) hu
    (ht.continuous_fderiv one_ne_zero) x
  rw [localDbar, (t.hasCompactSupport.hasFDerivAt_convolution_right
    (ContinuousLinearMap.mul ℝ ℂ) hu ht x).fderiv]
  change dbarCoefficient (∫ y, (ContinuousLinearMap.mul ℝ ℂ).precompR ℂ
    (u y) (fderiv ℝ t (x - y))) = _
  rw [← dbarCoefficient.integral_comp_comm hint]
  apply integral_congr_ae
  filter_upwards with y
  change dbarCoefficient (u y • fderiv ℝ t (x - y)) = _
  simp only [map_smul, smul_eq_mul, localDbar]

/-- The real normed bump as a complex-valued chart test function. -/
def chartMollifierTest (n : ℕ) : 𝓓((⊤ : Opens ℂ), ℂ) :=
  ⟨fun z => ((chartMollifier n).normed volume z : ℂ),
    Complex.ofRealCLM.contDiff.comp (chartMollifier n).contDiff_normed,
    (chartMollifier n).hasCompactSupport_normed.comp_left
      (g := fun r : ℝ => (r : ℂ)) (by simp), subset_univ _⟩

theorem chartMollify_eq_convolution_test (n : ℕ) (f : ℂ → ℂ) :
    chartMollify n f = f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] chartMollifierTest n := by
  funext x
  rw [convolution_eq_swap]
  unfold chartMollify
  rw [convolution_def]
  apply integral_congr_ae
  filter_upwards with y
  change ((chartMollifier n).normed volume y) • f (x - y) =
    f (x - y) * ((chartMollifier n).normed volume y : ℂ)
  simp only [Complex.real_smul, mul_comm]

/-- Actual pointwise commutation, proved from the original weak test identity. -/
theorem ChartHasWeakDbar.mollify {u v : ChartL2} (h : ChartHasWeakDbar u v) (n : ℕ) :
    localDbar (chartMollify n u) = chartMollify n v := by
  rw [chartMollify_eq_convolution_test, chartMollify_eq_convolution_test]
  funext x
  rw [localDbar_convolution_test, h.kernel_integral]
  rfl

/-- Every compactly supported L2 weak derivative pair belongs to the closure of
literal chart tests. Compact support is imposed only almost everywhere on `u`. -/
theorem chartDbarClosedGraph_of_weak_compactSupport {u v : ChartL2}
    {K : Set ℂ} (hK : IsCompact K)
    (hu : ∀ᵐ z ∂volume, z ∉ K → u z = 0) (hweak : ChartHasWeakDbar u v) :
    (u, v) ∈ chartDbarClosedGraph := by
  obtain ⟨f, hfc, hf, hfu⟩ := chartL2_compactRepresentative hK hu
  let t : ℕ → 𝓓((⊤ : Opens ℂ), ℂ) := fun n => chartMollifyTest n f hf hfc
  have hm : ∀ n, chartMollify n f = chartMollify n u := by
    intro n
    exact convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (Filter.EventuallyEq.rfl) hfu
  have hd : ∀ n, chartTestL2 (chartDbar ⊤ (t n)) = chartMollifyL2 n v := by
    intro n
    apply Lp.ext
    filter_upwards [coeFn_chartTestL2 (chartDbar ⊤ (t n)),
      (chartMollify_memLp n (Lp.memLp v)).coeFn_toLp] with z hz hzv
    rw [hz]
    change (chartDbar ⊤ (t n)) z =
      ((chartMollify_memLp n (Lp.memLp v)).toLp (chartMollify n v)) z
    rw [hzv]
    change localDbar (chartMollify n f) z = chartMollify n v z
    rw [hm n, hweak.mollify n]
  have hleft : Tendsto (fun n => chartTestL2 (t n)) atTop (𝓝 u) :=
    chartMollifyTest_tendsto hf hfc hfu
  have hright : Tendsto (fun n => chartTestL2 (chartDbar ⊤ (t n))) atTop (𝓝 v) := by
    simp_rw [hd]
    exact chartMollifyL2_tendsto v
  exact (LinearMap.range chartDbarTestGraph).isClosed_topologicalClosure.mem_of_tendsto
    (hleft.prodMk_nhds hright) (Eventually.of_forall fun n => chartDbarTestGraph_mem (t n))

end ArithCoh.Archimedean
