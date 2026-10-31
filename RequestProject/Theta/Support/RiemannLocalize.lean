module

public import RequestProject.Theta.Surface.WedgeIntegral
public import RequestProject.Archimedean.ChartWirtinger

/-!
# Riemann's theorem, layer R5 (continued): localising 2-form integrals to one chart

Plan step R5 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`). A complex 2-form on the atlas is a family of
chart densities `hᵢ` with `hᵢ(z) = |τ′(z)|² hⱼ(τ(z))` (`τ` the transition). Its integral over `M`
through a chart partition reduces to a single chart integral when the form is supported in a
compact subset of that chart (`sum_partition_integral_eq_chart`). This is how the cutoff terms
`∂̄χ_q · G · ω` of the global Stokes identity are read in the chart of the zero `q`.

* `dbarCoefficient_comp_mul`, **`localDbar_comp_holo`**: `∂̄(F ∘ τ) = (∂̄F ∘ τ) · conj τ′`;
* `setIntegral_density_change_cplx`: the change of variables for complex densities;
* **`sum_partition_integral_eq_chart`**.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory
open scoped Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Archimedean (localDbar dbarCoefficient dbarCoefficient_apply)

universe u

/-- A real-linear map `ℂ → ℂ` is determined by its values at `1` and `I`. -/
theorem realCLM_apply_eq (D : ℂ →L[ℝ] ℂ) (w : ℂ) : D w = D 1 * w.re + D I * w.im := by
  conv_lhs => rw [← Complex.re_add_im w]
  rw [show (w.re : ℂ) + w.im * I = w.re • (1 : ℂ) + w.im • I by
    simp [Complex.real_smul]]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  ring

/-- `∂̄`-coefficient of `D ∘ (a ·)` is `∂̄`-coefficient of `D` times `conj a`. -/
theorem dbarCoefficient_comp_mul (D : ℂ →L[ℝ] ℂ) (a : ℂ) :
    dbarCoefficient (D.comp ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ)) =
      dbarCoefficient D * (starRingEnd ℂ) a := by
  simp only [dbarCoefficient_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, one_mul]
  rw [realCLM_apply_eq D a, realCLM_apply_eq D (I * a)]
  have hc : (starRingEnd ℂ) a = a.re - a.im * I := by
    apply Complex.ext <;> simp
  rw [hc]
  simp only [mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- **The chain rule for `∂̄` under a holomorphic change of variables.** -/
theorem localDbar_comp_holo {F τ : ℂ → ℂ} {z a : ℂ} (hF : DifferentiableAt ℝ F (τ z))
    (hτ : HasDerivAt τ a z) :
    localDbar (F ∘ τ) z = localDbar F (τ z) * (starRingEnd ℂ) a := by
  rw [ArithCoh.Archimedean.localDbar, ArithCoh.Archimedean.localDbar,
    (hF.hasFDerivAt.comp z (hτ.hasFDerivAt.restrictScalars ℝ)).fderiv]
  exact dbarCoefficient_comp_mul _ a

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-- **Change of chart for a complex 2-form density**, vanishing off the overlap in both charts. -/
theorem setIntegral_density_change_cplx (h : S.ι → ℂ → ℂ) (i j : S.ι)
    (hcoc : ∀ z ∈ (transition S.chart i j).source,
      h i z = (normSq (deriv (transition S.chart i j) z) : ℂ) * h j (transition S.chart i j z))
    (hi : ∀ z ∈ (S.chart i).target, (S.chart i).symm z ∉ (S.chart j).source → h i z = 0)
    (hj : ∀ w ∈ (S.chart j).target, (S.chart j).symm w ∉ (S.chart i).source → h j w = 0) :
    ∫ z in (S.chart i).target, h i z = ∫ w in (S.chart j).target, h j w := by
  set τ := transition S.chart i j
  have hUi : τ.source ⊆ (S.chart i).target := fun z hz => hz.1
  have hVj : τ.target ⊆ (S.chart j).target := fun w hw => hw.1
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (S.chart i).open_target.measurableSet hUi
      (fun z hz => hi z hz.1 (fun h => hz.2 ⟨hz.1, h⟩)),
    setIntegral_eq_of_subset_of_forall_diff_eq_zero (S.chart j).open_target.measurableSet hVj
      (fun w hw => hj w hw.1 (fun h => hw.2 ⟨hw.1, h⟩)),
    ← τ.image_source_eq_target]
  have hderiv : ∀ z ∈ τ.source, HasFDerivWithinAt τ
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv τ z)).restrictScalars ℝ) τ.source z :=
    fun z hz => ((transition_hasDerivAt S.chart S.holo i j hz).hasFDerivAt.restrictScalars ℝ
      |>.hasFDerivWithinAt)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume τ.open_source.measurableSet hderiv
    τ.injOn]
  refine setIntegral_congr_fun τ.open_source.measurableSet fun z hz => ?_
  rw [det_restrictScalars_toSpanSingleton, abs_of_nonneg (Complex.normSq_nonneg _), hcoc z hz,
    Complex.real_smul]

/-- **Localisation**: the partition integral of a complex 2-form supported in a compact subset of
the chart `j` is its integral in the chart `j`. -/
theorem sum_partition_integral_eq_chart [CompactSpace M] (P : ChartPartition S) (h : S.ι → ℂ → ℂ)
    (hcoc : ∀ i j, ∀ z ∈ (transition S.chart i j).source,
      h i z = (normSq (deriv (transition S.chart i j) z) : ℂ) * h j (transition S.chart i j z))
    (hcont : ∀ i, ContinuousOn (h i) (S.chart i).target) (j : S.ι) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ (S.chart j).source)
    (hvan : ∀ i, ∀ z ∈ (S.chart i).target, (S.chart i).symm z ∉ K → h i z = 0) :
    ∑ i ∈ @Finset.univ _ S.fintype, ∫ z in (S.chart i).target,
      ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) * h i z =
      ∫ w in (S.chart j).target, h j w := by
  letI := S.fintype
  set ρ := P.toPartitionOfUnity
  have hρc : ∀ k l, ContinuousOn (fun z => ρ k ((S.chart l).symm z)) (S.chart l).target :=
    fun k l => (ρ k).continuous.comp_continuousOn (S.chart l).continuousOn_symm
  have hstep : ∀ i, ∫ z in (S.chart i).target, ((ρ i ((S.chart i).symm z) : ℝ) : ℂ) * h i z =
      ∫ w in (S.chart j).target, ((ρ i ((S.chart j).symm w) : ℝ) : ℂ) * h j w := by
    intro i
    refine setIntegral_density_change_cplx
      (fun k z => ((ρ i ((S.chart k).symm z) : ℝ) : ℂ) * h k z) i j (fun z hz => ?_)
      (fun z hz hz' => ?_) (fun w hw hw' => ?_)
    · have hp : (S.chart j).symm (transition S.chart i j z) = (S.chart i).symm z :=
        (S.chart j).left_inv hz.2
      simp only [hp, hcoc i j z hz]
      ring
    · simp only
      rw [hvan i z hz fun hK' => hz' (hKs hK'), mul_zero]
    · simp only
      rw [image_eq_zero_of_notMem_tsupport fun h => hw' (P.subordinate i h), ofReal_zero, zero_mul]
  rw [Finset.sum_congr rfl fun i _ => hstep i]
  have hint : ∀ i, IntegrableOn (fun w => ((ρ i ((S.chart j).symm w) : ℝ) : ℂ) * h j w)
      (S.chart j).target := fun i =>
    integrableOn_target_of_vanishC j ((continuous_ofReal.comp_continuousOn (hρc i j)).mul (hcont j))
      hK hKs fun w hw hwK => by simp [hvan j w hw hwK]
  rw [← integral_finset_sum _ fun i _ => hint i]
  refine setIntegral_congr_fun (S.chart j).open_target.measurableSet fun w _ => ?_
  rw [← Finset.sum_mul, ← ofReal_sum]
  have h1 : ∑ i, ρ i ((S.chart j).symm w) = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ _)
  simp [h1]

end ArithCoh.Theta
