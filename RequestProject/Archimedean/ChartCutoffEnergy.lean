module

public import RequestProject.Archimedean.ChartRellich
public import RequestProject.Archimedean.ChartSmoothCompactLocalization
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Actual smooth cutoff estimates for the dbar graph energy

Multiplication uses the original scalar functions and the real Frechet
derivative. The coefficient and its dbar derivative are bounded for an actual
compactly supported smooth bump; the constants are proved to exist.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set
open scoped Distributions ContDiff

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

def chartTestMul (χ : ℂ → ℂ) (hχ : ContDiff ℝ ∞ χ) (f : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) where
  toFun z := χ z * f z
  contDiff' := hχ.mul f.contDiff
  hasCompactSupport' := f.hasCompactSupport.mul_left
  tsupport_subset' := tsupport_mul_subset_right.trans f.tsupport_subset

theorem localDbar_mul {χ f : ℂ → ℂ} {z : ℂ}
    (hχ : DifferentiableAt ℝ χ z) (hf : DifferentiableAt ℝ f z) :
    localDbar (fun w => χ w * f w) z = χ z * localDbar f z + localDbar χ z * f z := by
  simp only [localDbar, dbarCoefficient_apply, fderiv_fun_mul hχ hf,
    ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem norm_sq_add_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have hs := sq_nonneg (‖a‖ - ‖b‖)
  nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a + b)]

theorem chartTestMul_energy (χ : ℂ → ℂ) (hχ : ContDiff ℝ ∞ χ)
    {C D : ℝ}
    (hχbound : ∀ z, ‖χ z‖ ≤ C) (hδbound : ∀ z, ‖localDbar χ z‖ ≤ D)
    (f : 𝓓(Ω, ℂ)) :
    (∫ z, ‖localDbar (chartTestMul χ hχ f) z‖ ^ 2) ≤
      2 * C ^ 2 * (∫ z, ‖localDbar f z‖ ^ 2) + 2 * D ^ 2 * (∫ z, ‖f z‖ ^ 2) := by
  have hf := (contDiff_infty_iff_fderiv.mp f.contDiff).1
  have hc := (contDiff_infty_iff_fderiv.mp hχ).1
  have hp : ∀ z, ‖localDbar (chartTestMul χ hχ f) z‖ ^ 2 ≤
      (2 * C ^ 2) * ‖localDbar f z‖ ^ 2 + (2 * D ^ 2) * ‖f z‖ ^ 2 := by
    intro z
    change ‖localDbar (fun w => χ w * f w) z‖ ^ 2 ≤ _
    rw [localDbar_mul (hc z) (hf z)]
    have h1 : ‖χ z * localDbar f z‖ ^ 2 ≤ C ^ 2 * ‖localDbar f z‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hχbound z) 2) (sq_nonneg _)
    have h2 : ‖localDbar χ z * f z‖ ^ 2 ≤ D ^ 2 * ‖f z‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hδbound z) 2) (sq_nonneg _)
    exact (norm_sq_add_le _ _).trans (by linarith)
  have hfi := integrable_test_norm_sq f
  have hdi : Integrable (fun z => ‖localDbar f z‖ ^ 2) :=
    integrable_test_norm_sq (chartDbar Ω f)
  have hci : Integrable (fun z => ‖localDbar (chartTestMul χ hχ f) z‖ ^ 2) :=
    integrable_test_norm_sq (chartDbar Ω (chartTestMul χ hχ f))
  have hi := integral_mono hci ((hdi.const_mul (2 * C ^ 2)).add
    (hfi.const_mul (2 * D ^ 2))) hp
  simp only [Pi.add_apply] at hi
  rw [integral_add (hdi.const_mul (2 * C ^ 2)) (hfi.const_mul (2 * D ^ 2)),
    integral_const_mul, integral_const_mul] at hi
  exact hi

def chartTestCutoff {a : ℂ} (b : ContDiffBump a) (f : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) :=
  chartTestMul (fun z => (b z : ℂ)) (Complex.ofRealCLM.contDiff.comp b.contDiff) f

theorem chartTestCutoff_apply {a : ℂ} (b : ContDiffBump a) (f : 𝓓(Ω, ℂ)) (z : ℂ) :
    chartTestCutoff b f z = b z • f z := by
  change (b z : ℂ) * f z = b z • f z
  rw [Complex.real_smul]

theorem chartTestCutoff_support {a : ℂ} (b : ContDiffBump a) (f : 𝓓(Ω, ℂ)) :
    tsupport (chartTestCutoff b f) ⊆ Metric.closedBall a b.rOut := by
  have heq : (chartTestCutoff b f : ℂ → ℂ) = chartSmoothCutoff b f := by
    funext z
    exact chartTestCutoff_apply b f z
  rw [heq, ← b.tsupport_eq]
  exact chartSmoothCutoff_tsupport_subset b f

def chartComplexBump {a : ℂ} (b : ContDiffBump a) : 𝓓((⊤ : Opens ℂ), ℂ) where
  toFun z := (b z : ℂ)
  contDiff' := Complex.ofRealCLM.contDiff.comp b.contDiff
  hasCompactSupport' := b.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  tsupport_subset' := subset_univ _

theorem exists_chartTestCutoff_energy_bound {a : ℂ} (b : ContDiffBump a) :
    ∃ D ≥ 0, ∀ f : 𝓓(Ω, ℂ),
      (∫ z, ‖localDbar (chartTestCutoff b f) z‖ ^ 2) ≤
        2 * (∫ z, ‖localDbar f z‖ ^ 2) + 2 * D ^ 2 * (∫ z, ‖f z‖ ^ 2) := by
  have hcont := (chartDbar ⊤ (chartComplexBump b)).contDiff.continuous
  obtain ⟨D, hD⟩ := hcont.bounded_above_of_compact_support
    (chartDbar ⊤ (chartComplexBump b)).hasCompactSupport
  refine ⟨max D 0, le_max_right _ _, ?_⟩
  intro f
  have hc : ∀ z, ‖(b z : ℂ)‖ ≤ (1 : ℝ) := by
    intro z
    simpa only [Complex.norm_real, Real.norm_of_nonneg b.nonneg] using (b.le_one : b z ≤ 1)
  have hd : ∀ z, ‖localDbar (fun w => (b w : ℂ)) z‖ ≤ max D 0 :=
    fun z => (hD z).trans (le_max_left _ _)
  simpa only [chartTestCutoff, one_pow, mul_one] using chartTestMul_energy
    (fun z => (b z : ℂ)) (Complex.ofRealCLM.contDiff.comp b.contDiff)
    hc hd f

theorem chartTestCutoff_norm_le {a : ℂ} (b : ContDiffBump a) (f : 𝓓(Ω, ℂ)) :
    ‖chartTestL2 (chartTestCutoff b f)‖ ≤ ‖chartTestL2 f‖ := by
  have hp : ∀ z, ‖chartTestCutoff b f z‖ ^ 2 ≤ ‖f z‖ ^ 2 := by
    intro z
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [chartTestCutoff_apply, norm_smul, Real.norm_of_nonneg b.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) b.le_one
  have hi := integral_mono (integrable_test_norm_sq (chartTestCutoff b f))
    (integrable_test_norm_sq f) hp
  rw [← chartTestL2_norm_sq, ← chartTestL2_norm_sq] at hi
  nlinarith [norm_nonneg (chartTestL2 f), norm_nonneg (chartTestL2 (chartTestCutoff b f))]

theorem chartTestCutoff_support_zero {a : ℂ} (b : ContDiffBump a) (f : 𝓓(Ω, ℂ)) :
    tsupport (chartTestCutoff b f) ⊆ Metric.closedBall (0 : ℂ) (‖a‖ + b.rOut) := by
  intro z hz
  have hb := chartTestCutoff_support b f hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hb
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z - a) a
    _ ≤ b.rOut + ‖a‖ := add_le_add hb (le_refl ‖a‖)
    _ = ‖a‖ + b.rOut := add_comm _ _

/-- A fixed genuine cutoff makes graph-energy bounded test families precompact,
even when their original supports are not contained in one fixed ball. -/
theorem isCompact_closure_chartTestCutoff {a : ℂ} (b : ContDiffBump a)
    (S : Set (𝓓(Ω, ℂ))) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hbdd : ∀ f ∈ S, ‖chartTestL2 f‖ ≤ M)
    (henergy : ∀ f ∈ S, (∫ z, ‖localDbar f z‖ ^ 2) ≤ B ^ 2) :
    IsCompact (closure (chartTestL2 '' (chartTestCutoff b '' S))) := by
  obtain ⟨D, hD, hcut⟩ := exists_chartTestCutoff_energy_bound (Ω := Ω) b
  apply isCompact_closure_chartTestL2 (chartTestCutoff b '' S) (R := ‖a‖ + b.rOut) (M := M)
    (B := 2 * (B + D * M)) (by positivity)
  · rintro _ ⟨f, hf, rfl⟩
    exact (chartTestCutoff_norm_le b f).trans (hbdd f hf)
  · rintro _ ⟨f, hf, rfl⟩
    exact chartTestCutoff_support_zero b f
  · rintro _ ⟨f, hf, rfl⟩
    have hn : (∫ z, ‖f z‖ ^ 2) ≤ M ^ 2 := by
      rw [← chartTestL2_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbdd f hf) 2
    have hbound := (hcut f).trans (add_le_add
      (mul_le_mul_of_nonneg_left (henergy f hf) (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ 2 * D ^ 2)))
    nlinarith only [hbound, sq_nonneg B, sq_nonneg (D * M),
      mul_nonneg hB (mul_nonneg hD hM)]

end ArithCoh.Archimedean
