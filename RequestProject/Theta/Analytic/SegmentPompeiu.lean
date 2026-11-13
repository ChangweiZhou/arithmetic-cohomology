module

public import RequestProject.Theta.Analytic.SegmentFunction
public import RequestProject.Archimedean.ComplexFibreAnalyticRRLocal
public import RequestProject.Archimedean.ChartCauchyKernel
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Convolution
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Cauchy–Pompeiu along a segment, and the key pairing `∫ θ_s · f = π ∫_s f dz`

Port of jacobian-variety `JacobianChallenge.Analysis.integral_dbar_mul_log` (`Analysis/SegmentCP.lean`, MIT licence,
https://github.com/tangentproofs/jacobian-variety), on our `localDbar` and the built Cauchy–Pompeiu identity
`complexFibreRR_cauchyPompeiu`:

* `log_div_eq_integral`: off the segment, `log ((z − b)/(z − a)) = −(b − a) ∫₀¹ (z − b_t)⁻¹ dt`;
* `volume_segment`: segments are Lebesgue-null;
* **`integral_dbar_mul_log`**: `∫ ∂̄φ · log ((z − b)/(z − a)) = π (b − a) ∫₀¹ φ(b_t) dt` for `C¹` compactly supported `φ`;
* **`integral_segTheta_mul`** (the key pairing): for `f` holomorphic on an open set containing `tsupport χ`, with `χ`
  compactly supported, `∫ segTheta · f = π (b − a) ∫₀¹ f(b_t) dt = π ∫_{[a,b]} f dz`.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory Metric
open scoped Topology ContDiff Convolution
open ArithCoh.Archimedean

namespace ArithCoh.Theta

/-- The point `a + t (b − a)`. -/
abbrev segPt (a b : ℂ) (t : ℝ) : ℂ := a + t * (b - a)

theorem continuous_segPt (a b : ℂ) : Continuous (segPt a b) := by
  unfold segPt; fun_prop

theorem segPt_mem_segment (a b : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    segPt a b t ∈ segment ℝ a b := by
  rw [segment_eq_image']
  exact ⟨t, ht, by simp [segPt, Complex.real_smul]⟩

theorem sub_segPt_ne_zero {a b z : ℂ} (hz : z ∉ segment ℝ a b) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : z - segPt a b t ≠ 0 := fun h =>
  hz (sub_eq_zero.mp h ▸ segPt_mem_segment a b ht)

theorem div_mem_slitPlane' {a b z : ℂ} (hz : z ∉ segment ℝ a b) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (z - segPt a b t) / (z - a) ∈ slitPlane := by
  have hza : z - a ≠ 0 := fun h => hz (sub_eq_zero.mp h ▸ left_mem_segment ℝ a b)
  rw [mem_slitPlane_iff_not_le_zero]
  intro hle
  rw [Complex.le_def] at hle
  set y := (z - segPt a b t) / (z - a)
  have hy : y = ((y.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hle.2])
  set s : ℝ := -y.re
  have hle1 : y.re ≤ 0 := by simpa using hle.1
  have hs : 0 ≤ s := by simp only [s]; linarith
  have heq : z - segPt a b t = -(s : ℂ) * (z - a) := by
    have : z - segPt a b t = y * (z - a) := by simp only [y]; field_simp
    rw [this, hy]; simp [s]
  apply hz
  rw [segment_eq_image']
  have h1s : (0 : ℝ) < 1 + s := by linarith
  refine ⟨t / (1 + s), ⟨by have := ht.1; positivity, ?_⟩, ?_⟩
  · rw [div_le_one h1s]; linarith [ht.2]
  · simp only [segPt] at heq
    have h1s' : (1 + (s : ℂ)) ≠ 0 := by exact_mod_cast h1s.ne'
    show a + ((t / (1 + s) : ℝ) : ℂ) * (b - a) = z
    push_cast
    field_simp
    linear_combination -heq

/-- **The logarithm as an integral along the segment.** -/
theorem log_div_eq_integral {a b z : ℂ} (hz : z ∉ segment ℝ a b) :
    Complex.log ((z - b) / (z - a)) = -(b - a) * ∫ t in (0 : ℝ)..1, (z - segPt a b t)⁻¹ := by
  have hza : z - a ≠ 0 := fun h => hz (sub_eq_zero.mp h ▸ left_mem_segment ℝ a b)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => Complex.log ((z - segPt a b t) / (z - a)))
      (-(b - a) * (z - segPt a b t)⁻¹) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : HasDerivAt (fun t : ℝ => (z - segPt a b t) / (z - a)) (-(b - a) / (z - a)) t := by
      have := ((((hasDerivAt_id t).ofReal_comp).mul_const (b - a)).const_add a).const_sub z
      simpa [segPt, neg_div] using this.div_const (z - a)
    convert h1.clog_real (div_mem_slitPlane' hz ht) using 1
    have hne := sub_segPt_ne_zero hz ht
    field_simp
  have hint : IntervalIntegrable (fun t : ℝ => -(b - a) * (z - segPt a b t)⁻¹) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact (continuousAt_const.mul (((continuous_const.sub (continuous_segPt a b)).continuousAt).inv₀
      (sub_segPt_ne_zero hz ht))).continuousWithinAt
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    hderiv hint]
  simp [segPt]

/-- A segment in `ℂ` is Lebesgue-null. -/
theorem volume_segment (a b : ℂ) : volume (segment ℝ a b) = 0 := by
  refine measure_mono_null ?_ (Measure.addHaar_affineSubspace volume (affineSpan ℝ {a, b}) ?_)
  · rw [segment_eq_image_lineMap]
    rintro _ ⟨t, -, rfl⟩
    exact AffineMap.lineMap_mem_affineSpan_pair t a b
  · intro htop
    have hdir := congrArg AffineSubspace.direction htop
    rw [direction_affineSpan, AffineSubspace.direction_top, vectorSpan_pair] at hdir
    have h1 := finrank_span_le_card (R := ℝ) ({a -ᵥ b} : Set ℂ)
    rw [hdir, finrank_top, Complex.finrank_real_complex] at h1
    simp at h1

theorem localDbar_continuous {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) : Continuous (localDbar φ) :=
  (dbarCoefficient.restrictScalars ℝ).continuous.comp (hφ.continuous_fderiv one_ne_zero)

theorem hasCompactSupport_localDbar {φ : ℂ → ℂ} (hs : HasCompactSupport φ) :
    HasCompactSupport (localDbar φ) :=
  HasCompactSupport.intro hs.isCompact fun z hz => by
    rw [localDbar, (notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq]
    simp

theorem locallyIntegrable_inv_norm : LocallyIntegrable (fun z : ℂ => ‖z‖⁻¹) := by
  intro x
  obtain ⟨U, hU, hi⟩ := complexInv_locallyIntegrable x
  exact ⟨U, hU, by simpa [norm_inv] using hi.norm⟩

/-- **Cauchy–Pompeiu along a segment.** -/
theorem integral_dbar_mul_log {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (a b : ℂ) :
    ∫ z, localDbar φ z * Complex.log ((z - b) / (z - a)) =
      Real.pi * (b - a) * ∫ t in (0 : ℝ)..1, φ (segPt a b t) := by
  have hDc : Continuous (localDbar φ) := localDbar_continuous hφ
  have hDs : HasCompactSupport (localDbar φ) := hasCompactSupport_localDbar hs
  have hae : (fun z => localDbar φ z * Complex.log ((z - b) / (z - a))) =ᵐ[volume]
      fun z => -(b - a) * ∫ t in (0 : ℝ)..1, localDbar φ z * (z - segPt a b t)⁻¹ := by
    have hnull : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ segment ℝ a b :=
      measure_eq_zero_iff_ae_notMem.mp (volume_segment a b)
    filter_upwards [hnull] with z hz
    rw [log_div_eq_integral hz, intervalIntegral.integral_const_mul]
    ring
  rw [integral_congr_ae hae, integral_const_mul]
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun (t : ℝ) (z : ℂ) => localDbar φ z * (z - segPt a b t)⁻¹)
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    exact (hDc.measurable.comp measurable_snd).mul
      ((continuous_snd.sub ((continuous_segPt a b).comp continuous_fst)).measurable.inv)
  have hconv : Continuous fun c : ℂ => ∫ z, ‖localDbar φ z‖ * ‖z - c‖⁻¹ := by
    have hc := (hDs.norm).continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      locallyIntegrable_inv_norm hDc.norm
    refine hc.congr fun c => ?_
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    rw [← integral_sub_left_eq_self _ (μ := volume) c]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [sub_sub_cancel, norm_sub_rev c z, mul_comm]
  have hint : Integrable (Function.uncurry fun (t : ℝ) (z : ℂ) => localDbar φ z * (z - segPt a b t)⁻¹)
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod volume) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨ae_of_all _ fun t => ?_, ?_⟩
    · simpa [mul_comm] using complexFibreRR_cauchyPompeiu_integrable hs hφ (segPt a b t)
    · have : Continuous fun t : ℝ => ∫ z, ‖localDbar φ z * (z - segPt a b t)⁻¹‖ := by
        refine (hconv.comp (continuous_segPt a b)).congr fun t => ?_
        simp [norm_inv]
      exact (this.integrableOn_Icc (a := 0) (b := 1)).mono_set
        (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
  rw [← intervalIntegral_integral_swap hint]
  have hinner : ∀ t : ℝ, ∫ z, localDbar φ z * (z - segPt a b t)⁻¹ =
      -((Real.pi : ℂ) * φ (segPt a b t)) := by
    intro t
    rw [← neg_mul, ← complexFibreRR_cauchyPompeiu hs hφ (segPt a b t)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  ring

/-- **The key pairing**: `∫ segTheta · f = π (b − a) ∫₀¹ f(b_t) dt` for `f` holomorphic near the
support of a compactly supported cutoff. -/
theorem integral_segTheta_mul {a b : ℂ} (c : SegCutoff a b) (hc : HasCompactSupport c.χ)
    {W : Set ℂ} (hW : IsOpen W) (hsupp : tsupport c.χ ⊆ W) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f W) :
    ∫ z, segTheta c z * f z = Real.pi * (b - a) * ∫ t in (0 : ℝ)..1, f (segPt a b t) := by
  -- `φ = χ f`, extended by zero off `W`
  set φ : ℂ → ℂ := fun z => (c.χ z : ℂ) * f z
  have hφc : HasCompactSupport φ := HasCompactSupport.intro hc.isCompact fun z hz => by
    simp [φ, image_eq_zero_of_notMem_tsupport hz]
  have hφs : ContDiff ℝ 1 φ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ W
    · exact ((chi_contDiff c).contDiffAt.of_le (by decide)).mul
        ((hf.analyticAt (hW.mem_nhds hz)).contDiffAt.restrict_scalars ℝ)
    · have hev : φ =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport c.χ).isOpen_compl.mem_nhds
          (fun h => hz (hsupp h))] with w hw
        simp [φ, image_eq_zero_of_notMem_tsupport hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have h := integral_dbar_mul_log hφs hφc a b
  have hpt : ∀ z, localDbar φ z * Complex.log ((z - b) / (z - a)) = segTheta c z * f z := by
    intro z
    by_cases hz : z ∈ W
    · have hfz : DifferentiableAt ℂ f z := hf.differentiableAt (hW.mem_nhds hz)
      have hχ : DifferentiableAt ℝ (fun w => (c.χ w : ℂ)) z :=
        (chi_contDiff c).differentiable (by simp) z
      have hprod : HasFDerivAt φ ((c.χ z : ℂ) • fderiv ℝ f z + f z • fderiv ℝ (fun w => (c.χ w : ℂ)) z) z :=
        hχ.hasFDerivAt.mul (hfz.restrictScalars ℝ).hasFDerivAt
      have hf0 : dbarCoefficient (fderiv ℝ f z) = 0 := localDbar_eq_zero_of_differentiableAt hfz
      rw [localDbar, hprod.fderiv]
      simp only [map_add, map_smul, smul_eq_mul, hf0, mul_zero, zero_add, segTheta, segLog,
        segRatio, localDbar]
      ring
    · have h0 : localDbar (fun w => (c.χ w : ℂ)) z = 0 := by
        have hev : (fun w => (c.χ w : ℂ)) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hsupp h))] with w hw
          simp [hw]
        rw [localDbar, hev.fderiv_eq]
        simp
      have h1 : localDbar φ z = 0 := by
        have hev : φ =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport c.χ).isOpen_compl.mem_nhds
            (fun h => hz (hsupp h))] with w hw
          simp [φ, image_eq_zero_of_notMem_tsupport hw]
        rw [localDbar, hev.fderiv_eq]
        simp
      rw [h1, segTheta, h0]
      ring
  simp_rw [hpt] at h
  rw [h]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  have hmem : segPt a b t ∈ c.U := c.seg_sub (segPt_mem_segment a b (by
    rwa [uIcc_of_le zero_le_one] at ht))
  simp [φ, c.eq_one _ hmem]

end ArithCoh.Theta
