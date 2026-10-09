module

public import RequestProject.Archimedean.ChartWeakDbarSmoothRegularity
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The pointwise equation satisfied by the smooth weak representative

Local distribution uniqueness supplies the final derivative identity. This is
proved separately from existence of a smooth a.e. representative, so neither
holomorphicity nor the inhomogeneous pointwise equation is silently assumed.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter Metric
open scoped Distributions ContDiff Topology Convolution

namespace ArithCoh.Archimedean

private theorem integral_localDbar_mul_of_integrable (f g : ℂ → ℂ)
    (h1 : Integrable (fun z => fderiv ℝ f z 1 * g z))
    (hI : Integrable (fun z => fderiv ℝ f z Complex.I * g z)) :
    (∫ z, localDbar f z * g z) =
      (2 : ℂ)⁻¹ * (∫ z, fderiv ℝ f z 1 * g z) +
      ((2 : ℂ)⁻¹ * Complex.I) * (∫ z, fderiv ℝ f z Complex.I * g z) := by
  have he : (fun z => localDbar f z * g z) =
      (fun z => (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 * g z) +
        ((2 : ℂ)⁻¹ * Complex.I) * (fderiv ℝ f z Complex.I * g z)) := by
    funext z
    simp only [localDbar, dbarCoefficient_apply]
    ring
  rw [he, integral_add (h1.const_mul _) (hI.const_mul _)]
  simp only [integral_const_mul]

/-- Integration by parts needs compact support only on the test, while the
other factor may be any globally smooth function. -/
theorem smooth_test_localDbar_integration_by_parts {f : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (t : 𝓓((⊤ : Opens ℂ), ℂ)) :
    (∫ z, localDbar f z * t z) + (∫ z, f z * localDbar t z) = 0 := by
  have hD (v : ℂ) : Integrable (fun z => fderiv ℝ f z v * t z) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((contDiff_infty_iff_fderiv.mp hf).2.continuous.clm_apply
        continuous_const).mul t.contDiff.continuous
    · exact t.hasCompactSupport.mul_left
  have hT (v : ℂ) : Integrable (fun z => fderiv ℝ t z v * f z) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((contDiff_infty_iff_fderiv.mp t.contDiff).2.continuous.clm_apply
        continuous_const).mul hf.continuous
    · exact (t.hasCompactSupport.fderiv_apply ℝ v).mul_right
  have hIBP (v : ℂ) : (∫ z, f z * fderiv ℝ t z v) =
      -(∫ z, fderiv ℝ f z v * t z) := by
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hD v)
      (by simpa only [mul_comm] using hT v)
      ((hf.continuous.mul t.contDiff.continuous).integrable_of_hasCompactSupport
        t.hasCompactSupport.mul_left)
      (hf.differentiable (by simp)) (t.contDiff.differentiable (by simp))
  have hswap : (∫ z, f z * localDbar t z) = ∫ z, localDbar t z * f z := by
    congr 1
    funext z
    ring
  rw [hswap, integral_localDbar_mul_of_integrable f t (hD 1) (hD Complex.I),
    integral_localDbar_mul_of_integrable t f (hT 1) (hT Complex.I)]
  have h1 := hIBP 1
  have hI := hIBP Complex.I
  simp only [mul_comm (f _)] at h1 hI
  rw [h1, hI]
  ring

/-- Continuity near the support is sufficient for integrability of a local
coefficient against a compactly supported test. -/
theorem chartLocalCoefficient_mul_test_integrable {v : ℂ → ℂ} {U : Set ℂ}
    (hv : ContinuousOn v U) (t : 𝓓((⊤ : Opens ℂ), ℂ))
    (ht : tsupport (t : ℂ → ℂ) ⊆ U) : Integrable (fun z => v z * t z) volume := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right v t).trans (subset_tsupport t))).mp
  exact ((hv.mono ht).mul t.contDiff.continuous.continuousOn).integrableOn_compact' t.hasCompactSupport (isClosed_tsupport _).measurableSet

/-- A smooth a.e. representative of the actual local weak equation satisfies
the literal pointwise Wirtinger equation. -/
theorem ChartHasWeakDbarOn.eqOn_localDbar_of_contDiff_ae_eq
    {u : ChartL2} {v f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : ChartHasWeakDbarOn u v U) (hv : ContinuousOn v U)
    (hf : ContDiff ℝ ∞ f) (heq : ∀ᵐ z ∂volume, z ∈ U → f z = u z) :
    EqOn (localDbar f) v U := by
  have hdcont : Continuous (localDbar f) :=
    dbarCoefficient.continuous.comp (contDiff_infty_iff_fderiv.mp hf).2.continuous
  have hztest (t : 𝓓((⊤ : Opens ℂ), ℂ)) (ht : tsupport (t : ℂ → ℂ) ⊆ U) :
      (∫ z, (localDbar f z - v z) * t z) = 0 := by
    have htdu : (∫ z, f z * localDbar t z) = ∫ z, u z * localDbar t z := by
      apply integral_congr_ae
      filter_upwards [heq] with z hz
      by_cases hzt : localDbar t z = 0
      · simp only [hzt, mul_zero]
      · rw [hz (ht (chartDbar_support ⊤ t (subset_tsupport _ hzt)))]
    have hb := smooth_test_localDbar_integration_by_parts hf t
    rw [htdu] at hb
    have hh := h t ht
    have hid : (∫ z, localDbar f z * t z) = ∫ z, v z * t z := by
      exact (eq_neg_of_add_eq_zero_left hb).trans hh.symm
    have hif : Integrable (fun z => localDbar f z * t z) volume :=
      (hdcont.mul t.contDiff.continuous).integrable_of_hasCompactSupport
        t.hasCompactSupport.mul_left
    simp only [sub_mul]
    rw [integral_sub hif
      (chartLocalCoefficient_mul_test_integrable hv t ht), hid, sub_self]
  have hae : ∀ᵐ z ∂volume, z ∈ U → localDbar f z - v z = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hdcont.continuousOn.sub hv).locallyIntegrableOn hU.measurableSet)
    intro g hg hgc hgs
    let t : 𝓓((⊤ : Opens ℂ), ℂ) :=
      ⟨fun z => (g z : ℂ), Complex.ofRealCLM.contDiff.comp hg,
        hgc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp), subset_univ _⟩
    have hts : tsupport (t : ℂ → ℂ) ⊆ U :=
      (tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0) g).trans hgs
    have htzero := hztest t hts
    change (∫ z, (localDbar f z - v z) * (g z : ℂ)) = 0 at htzero
    simpa only [Complex.real_smul, mul_comm] using htzero
  have hae' : localDbar f =ᵐ[volume.restrict U] v := by
    apply (ae_restrict_iff' hU.measurableSet).mpr
    filter_upwards [hae] with z hz
    exact fun hzU => sub_eq_zero.mp (hz hzU)
  exact Measure.eqOn_open_of_ae_eq hae' hU hdcont.continuousOn hv

/-- Local weak solutions with smooth right-hand side have smooth
representatives satisfying the actual equation at every point of a smaller
disk, as well as agreeing with the original class almost everywhere. -/
theorem ChartHasWeakDbarOn.exists_contDiff_ae_eq_localDbar_eq_nhds
    {u : ChartL2} {v : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : ChartHasWeakDbarOn u v U) (hv : ContDiffOn ℝ ∞ v U)
    {a : ℂ} (ha : a ∈ U) :
    ∃ r > 0, ball a r ⊆ U ∧ ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
      (∀ᵐ z ∂volume, z ∈ ball a r → f z = u z) ∧
      EqOn (localDbar f) v (ball a r) := by
  obtain ⟨r, hr, hrU, f, hf, heq⟩ := h.exists_contDiff_ae_eq_nhds hU hv ha
  exact ⟨r, hr, hrU, f, hf, heq,
    (h.mono hrU).eqOn_localDbar_of_contDiff_ae_eq isOpen_ball
      (hv.continuousOn.mono hrU) hf heq⟩

end ArithCoh.Archimedean
