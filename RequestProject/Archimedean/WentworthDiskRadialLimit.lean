module

public import RequestProject.Archimedean.WentworthDiskRadialTrace
public import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false

/-! Strong L² boundary convergence of the actual interior harmonic field for
every original circle L² input. The proof uses Parseval and a summable bound. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCircle
open Filter
open scoped Topology
attribute [-simp] coeff_eq_integral

private theorem coeff_sub' (f g : H) (n : ℤ) : coeff (f - g) n = coeff f n - coeff g n := by
  simp only [coeff, map_sub, lp.coeFn_sub, Pi.sub_apply]

theorem radialTrace_sub_norm_sq (f : H) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ‖radialTrace f q - f‖ ^ 2 =
      ∑' n : ℤ, (q ^ n.natAbs - 1) ^ 2 * ‖coeff f n‖ ^ 2 := by
  rw [norm_sq_eq]
  apply tsum_congr
  intro n
  rw [coeff_sub', coeff_radialTrace f q hq0 hq1]
  have he : coeff f n * (((q ^ n.natAbs : ℝ) : ℂ)) - coeff f n =
      ((((q ^ n.natAbs - 1 : ℝ) : ℂ))) * coeff f n := by
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The genuine concentric-circle L² traces converge strongly to the original
boundary datum as their relative radius tends to one from inside. -/
theorem radialTrace_tendsto (f : H) : Tendsto (radialTrace f) (𝓝[<] (1 : ℝ)) (𝓝 f) := by
  have hs : Summable (fun n : ℤ => ‖coeff f n‖ ^ 2) := by
    simpa only [coeff_eq_integral] using (hasSum_sq_fourierCoeff f).summable
  have hq : ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), 0 ≤ q ∧ q < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with q hlt hpos
    exact ⟨hpos.le, hlt⟩
  have ht : Tendsto (fun q : ℝ => ∑' n : ℤ,
      (q ^ n.natAbs - 1) ^ 2 * ‖coeff f n‖ ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[<] (1 : ℝ)) hs
      (g := fun _ : ℤ => (0 : ℝ))
      (f := fun q : ℝ => fun n : ℤ => (q ^ n.natAbs - 1) ^ 2 * ‖coeff f n‖ ^ 2)
      (fun n => by
        have hc : Continuous (fun q : ℝ => (q ^ n.natAbs - 1) ^ 2 * ‖coeff f n‖ ^ 2) := by
          fun_prop
        simpa only [one_pow, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_mul] using
          (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ)))
      (by
        filter_upwards [hq] with q hq
        intro n
        have hp0 := pow_nonneg hq.1 n.natAbs
        have hp1 : q ^ n.natAbs ≤ 1 := pow_le_one₀ hq.1 hq.2.le
        have hb : (q ^ n.natAbs - 1) ^ 2 ≤ 1 := by nlinarith
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) hb)
    simpa only [tsum_zero] using h
  have he : (fun q : ℝ => ‖radialTrace f q - f‖ ^ 2) =ᶠ[𝓝[<] (1 : ℝ)]
      (fun q : ℝ => ∑' n : ℤ, (q ^ n.natAbs - 1) ^ 2 * ‖coeff f n‖ ^ 2) := by
    filter_upwards [hq] with q hq
    exact radialTrace_sub_norm_sq f q hq.1 hq.2
  have hn : Tendsto (fun q : ℝ => ‖radialTrace f q - f‖ ^ 2)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := (tendsto_congr' he).mpr ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hr := Real.continuous_sqrt.continuousAt.tendsto.comp hn
  change Tendsto (fun q : ℝ => Real.sqrt (‖radialTrace f q - f‖ ^ 2))
    (𝓝[<] (1 : ℝ)) (𝓝 (Real.sqrt 0)) at hr
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hr

/-- An actual harmonic Dirichlet extension exists for every original L² datum,
with genuine concentric-circle representatives and a strong radial boundary limit. -/
theorem exists_harmonic_disk_L2_extension (f : H) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℂ → ℂ, (∀ z : ℂ, ‖z‖ < ε → InnerProductSpace.HarmonicAt u z) ∧
      ∃ F : ℝ → H,
        (∀ q : ℝ, 0 ≤ q → q < 1 →
          (F q : Angle → ℂ) =ᵐ[AddCircle.haarAddCircle]
            fun θ => u ((((ε * q : ℝ) : ℂ)) * fourier 1 θ)) ∧
        Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 f) := by
  refine ⟨diskFourierField f ε, fun z hz => diskFourierField_harmonicAt f ε hε z hz,
    radialTrace f, ?_, radialTrace_tendsto f⟩
  intro q hq0 hq1
  have hr0 : 0 ≤ ε * q := mul_nonneg hε.le hq0
  have hr1 : ε * q < ε := by simpa only [mul_one] using mul_lt_mul_of_pos_left hq1 hε
  have he := radialTrace_ae_field f ε hε (ε * q) hr0 hr1
  have hratio : ε * q / ε = q := by field_simp [hε.ne']
  rw [hratio] at he
  exact he

end ArithCoh.Archimedean.WentworthCircle
end
