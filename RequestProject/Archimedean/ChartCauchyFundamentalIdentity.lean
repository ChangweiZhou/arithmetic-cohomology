module

public import RequestProject.Archimedean.ChartCauchyFundamental
public import RequestProject.Archimedean.ChartCauchyArea
public import RequestProject.Archimedean.ChartCauchySquareLimit

/-! # The genuine Cauchy fundamental-solution identity -/

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Metric
open scoped Topology ContDiff Interval

namespace ArithCoh.Archimedean

/-- Green's formula in the rectangle notation used for annulus assembly. -/
theorem rectBoundaryIntegral_div_id {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (a b c d : ℝ) (hzero : (0 : ℂ) ∉ [[a, b]] ×ℂ [[c, d]]) :
    rectBoundaryIntegral a b c d (fun z => φ z / z) =
      rectAreaIntegral a b c d
        (complexToProduct (fun z => (2 * I) * (z⁻¹ * localDbar φ z))) := by
  have h := integral_boundary_rect_div_id hφ ((a : ℂ) + c * I) ((b : ℂ) + d * I)
    (by
      intro z hz he
      apply hzero
      simpa [he] using hz)
  simpa [rectBoundaryIntegral, rectAreaIntegral, complexToProduct] using h

/-- Green's formula on the square annulus, with the pole genuinely excluded. -/
theorem squareAnnulus_div_id {φ : ℂ → ℂ} (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ 1 φ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    squareBoundaryIntegral R (fun z => φ z / z) -
      squareBoundaryIntegral r (fun z => φ z / z) =
      rectAreaIntegral (-R) R (-R) R
        (complexToProduct (fun z => (2 * I) * (z⁻¹ * localDbar φ z))) -
      rectAreaIntegral (-r) r (-r) r
        (complexToProduct (fun z => (2 * I) * (z⁻¹ * localDbar φ z))) := by
  have hR : 0 < R := hr.trans_le hrR
  have hint := integrable_complexToProduct
    ((complexInv_mul_localDbar_integrable hc hφ).const_mul (2 * I))
  apply squareAnnulus_green_of_rectangles hr hrR
    (hφ.continuous.continuousOn.div continuousOn_id (by simpa)) hint.integrableOn
  · apply rectBoundaryIntegral_div_id hφ
    simp only [uIcc_of_le (neg_le_neg hrR), uIcc_of_le (neg_le_self hR.le),
      mem_reProdIm, zero_re, zero_im, mem_Icc]
    intro h
    linarith [h.1.2]
  · apply rectBoundaryIntegral_div_id hφ
    simp only [uIcc_of_le hrR, uIcc_of_le (neg_le_self hR.le),
      mem_reProdIm, zero_re, zero_im, mem_Icc]
    intro h
    linarith [h.1.1]
  · apply rectBoundaryIntegral_div_id hφ
    simp only [uIcc_of_le (neg_le_self hr.le), uIcc_of_le (neg_le_neg hrR),
      mem_reProdIm, zero_re, zero_im, mem_Icc]
    intro h
    linarith [h.2.2]
  · apply rectBoundaryIntegral_div_id hφ
    simp only [uIcc_of_le (neg_le_self hr.le), uIcc_of_le hrR,
      mem_reProdIm, zero_re, zero_im, mem_Icc]
    intro h
    linarith [h.2.1]

/-- An outer square lying beyond the support has zero quotient boundary integral. -/
theorem squareBoundaryIntegral_div_eq_zero {φ : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hφ : ∀ z, R ≤ ‖z‖ → φ z = 0) :
    squareBoundaryIntegral R (fun z => φ z / z) = 0 := by
  have hh (s : ℝ) (hs : |s| = R) :
      (fun x : ℝ => φ (x + s * I) / (x + s * I)) = 0 := by
    funext x
    have hb : R ≤ ‖(x : ℂ) + s * I‖ := by
      simpa [hs] using Complex.abs_im_le_norm ((x : ℂ) + s * I)
    simp [hφ _ hb]
  have hv (s : ℝ) (hs : |s| = R) :
      (fun y : ℝ => φ (s + y * I) / (s + y * I)) = 0 := by
    funext y
    have hb : R ≤ ‖(s : ℂ) + y * I‖ := by
      simpa [hs] using Complex.abs_re_le_norm ((s : ℂ) + y * I)
    simp [hφ _ hb]
  unfold squareBoundaryIntegral
  dsimp only
  rw [hh (-R) (by simp [hR]), hh R (abs_of_nonneg hR),
    hv R (abs_of_nonneg hR), hv (-R) (by simp [hR])]
  simp

/-- The literal singular-kernel integral is `-π` times evaluation at the origin.
The assumptions are only continuous real differentiability and compact support. -/
theorem complexInv_mul_localDbar_integral {φ : ℂ → ℂ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) :
    (∫ z : ℂ, z⁻¹ * localDbar φ z) = -(Real.pi : ℂ) * φ 0 := by
  obtain ⟨R, hR, hs⟩ := hc.isBounded.subset_ball_lt 0 (0 : ℂ)
  have hout (z : ℂ) (hz : R ≤ ‖z‖) : z ∉ tsupport φ := by
    intro hm
    have hb := hs hm
    simp only [mem_ball, dist_zero_right] at hb
    exact (not_lt_of_ge hz) hb
  have hbzero : squareBoundaryIntegral R (fun z => φ z / z) = 0 :=
    squareBoundaryIntegral_div_eq_zero hR.le
      (fun z hz => image_eq_zero_of_notMem_tsupport (hout z hz))
  let g : ℝ × ℝ → ℂ :=
    complexToProduct (fun z => (2 * I) * (z⁻¹ * localDbar φ z))
  have hg : Integrable g (volume.prod volume) :=
    integrable_complexToProduct
      ((complexInv_mul_localDbar_integrable hc hφ).const_mul (2 * I))
  have hgs : ∀ p, p ∉ Ioc (-R) R ×ˢ Ioc (-R) R → g p = 0 := by
    intro p hp
    have hn : R ≤ ‖(p.1 : ℂ) + p.2 * I‖ := by
      by_contra hn
      have hn' : ‖(p.1 : ℂ) + p.2 * I‖ < R := lt_of_not_ge hn
      have hx : |p.1| < R := lt_of_le_of_lt
        (by simpa using Complex.abs_re_le_norm ((p.1 : ℂ) + p.2 * I)) hn'
      have hy : |p.2| < R := lt_of_le_of_lt
        (by simpa using Complex.abs_im_le_norm ((p.1 : ℂ) + p.2 * I)) hn'
      exact hp ⟨⟨(abs_lt.mp hx).1, (abs_lt.mp hx).2.le⟩,
        ⟨(abs_lt.mp hy).1, (abs_lt.mp hy).2.le⟩⟩
    simp [g, complexToProduct, localDbar, fderiv_of_notMem_tsupport ℝ (hout _ hn)]
  have houter : rectAreaIntegral (-R) R (-R) R g =
      (2 * I) * (∫ z : ℂ, z⁻¹ * localDbar φ z) := by
    rw [rectAreaIntegral_square_eq_integral hR.le hg hgs]
    change (∫ p, complexToProduct (fun z => (2 * I) * (z⁻¹ * localDbar φ z)) p
      ∂(volume.prod volume)) = _
    rw [integral_complexToProduct, integral_const_mul]
  have heq : (fun r => -squareBoundaryIntegral r (fun z => φ z / z)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun r => (2 * I) * (∫ z : ℂ, z⁻¹ * localDbar φ z) -
        rectAreaIntegral (-r) r (-r) r g) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hR)] with r hr hrR
    have h := squareAnnulus_div_id hc hφ hr hrR.le
    rw [hbzero, zero_sub, houter] at h
    exact h
  have hleft := (tendsto_squareBoundaryIntegral_div hφ.continuous).neg
  have hright : Tendsto
      (fun r => (2 * I) * (∫ z : ℂ, z⁻¹ * localDbar φ z) -
        rectAreaIntegral (-r) r (-r) r g)
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 * I) * (∫ z : ℂ, z⁻¹ * localDbar φ z) - 0)) :=
    tendsto_const_nhds.sub (tendsto_rectAreaIntegral_square_zero hg)
  have he := tendsto_nhds_unique (hleft.congr' heq) hright
  simp only [sub_zero] at he
  apply mul_left_cancel₀ (show (2 : ℂ) * I ≠ 0 by simp)
  calc
    (2 * I) * (∫ z : ℂ, z⁻¹ * localDbar φ z) = -((2 * Real.pi * I) * φ 0) := he.symm
    _ = (2 * I) * (-(Real.pi : ℂ) * φ 0) := by ring

end ArithCoh.Archimedean
