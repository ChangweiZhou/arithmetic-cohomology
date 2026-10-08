module

public import RequestProject.Archimedean.ChartCauchySquareBoundary

/-! # Quantitative and limiting Cauchy-kernel integrals on shrinking squares -/

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace ArithCoh.Archimedean

private theorem square_edge_norm_bounds {r x y : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r)
    (hxy : |x| = r ∨ |y| = r) :
    r ≤ ‖(x : ℂ) + y * I‖ ∧ ‖(x : ℂ) + y * I‖ ≤ 2 * r := by
  constructor
  · rcases hxy with h | h
    · simpa [h] using Complex.abs_re_le_norm ((x : ℂ) + y * I)
    · simpa [h] using Complex.abs_im_le_norm ((x : ℂ) + y * I)
  · have h := Complex.norm_le_abs_re_add_abs_im ((x : ℂ) + y * I)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      zero_mul, sub_zero, add_zero, add_im, mul_im, mul_one, zero_add] at h
    linarith

/-- A perimeter estimate for the literal square boundary integral. -/
theorem norm_squareBoundaryIntegral_le {r C : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hC : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ 2 * r → ‖f z‖ ≤ C) :
    ‖squareBoundaryIntegral r f‖ ≤ 8 * r * C := by
  have hedgeh (s : ℝ) (hs : |s| = r) :
      ‖∫ x : ℝ in -r..r, f (x + s * I)‖ ≤ C * (2 * r) := by
    convert intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -r) (b := r) (C := C) (f := fun x : ℝ => f (x + s * I)) ?_ using 1
    · congr 1
      rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]
      ring
    · intro x hx
      rw [uIoc_of_le (by linarith : -r ≤ r)] at hx
      have hb := square_edge_norm_bounds (abs_le.mpr ⟨hx.1.le, hx.2⟩) hs.le (Or.inr hs)
      exact hC _ hb.1 hb.2
  have hedgev (s : ℝ) (hs : |s| = r) :
      ‖∫ x : ℝ in -r..r, f (s + x * I)‖ ≤ C * (2 * r) := by
    convert intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -r) (b := r) (C := C) (f := fun x : ℝ => f (s + x * I)) ?_ using 1
    · congr 1
      rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]
      ring
    · intro x hx
      rw [uIoc_of_le (by linarith : -r ≤ r)] at hx
      have hb := square_edge_norm_bounds hs.le (abs_le.mpr ⟨hx.1.le, hx.2⟩) (Or.inl hs)
      exact hC _ hb.1 hb.2
  have h₁ := hedgeh (-r) (by simp [hr.le])
  have h₂ := hedgeh r (abs_of_pos hr)
  have h₃ := hedgev r (abs_of_pos hr)
  have h₄ := hedgev (-r) (by simp [hr.le])
  unfold squareBoundaryIntegral
  calc
    _ ≤ ‖(∫ x : ℝ in -r..r, f (x + (-r : ℝ) * I)) -
          (∫ x : ℝ in -r..r, f (x + r * I)) +
          I * (∫ x : ℝ in -r..r, f (r + x * I))‖ +
        ‖I * (∫ x : ℝ in -r..r, f ((-r : ℝ) + x * I))‖ := norm_sub_le _ _
    _ ≤ (‖∫ x : ℝ in -r..r, f (x + (-r : ℝ) * I)‖ +
          ‖∫ x : ℝ in -r..r, f (x + r * I)‖) +
          ‖I * (∫ x : ℝ in -r..r, f (r + x * I))‖ +
          ‖I * (∫ x : ℝ in -r..r, f ((-r : ℝ) + x * I))‖ := by
      gcongr
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 8 * r * C := by
      simp only [norm_mul, norm_I, one_mul]
      nlinarith

/-- Explicit error estimate.  The bound only concerns the annulus containing the four edges. -/
theorem norm_squareBoundaryIntegral_sub_div_le {r ε : ℝ} (hr : 0 < r)
    (hε : 0 ≤ ε) (φ : ℂ → ℂ) (c : ℂ)
    (hφ : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ 2 * r → ‖φ z - c‖ ≤ ε) :
    ‖squareBoundaryIntegral r (fun z => (φ z - c) / z)‖ ≤ 8 * ε := by
  have h := norm_squareBoundaryIntegral_le (C := ε / r) hr (f := fun z => (φ z - c) / z)
    (fun z hz₁ hz₂ => by
      rw [norm_div]
      exact div_le_div₀ hε (hφ z hz₁ hz₂) hr hz₁)
  convert h using 1 <;> field_simp [hr.ne'] <;> ring

/-- The weighted Cauchy kernel has integrable edges whenever the numerator is continuous. -/
theorem squareBoundaryIntegrable_div {r : ℝ} (hr : r ≠ 0) {φ : ℂ → ℂ}
    (hφ : Continuous φ) : SquareBoundaryIntegrable r (fun z => φ z / z) := by
  have hi := squareBoundaryIntegrable_inv hr
  have hh (s : ℝ) : Continuous (fun x : ℝ => φ (x + s * I)) :=
    hφ.comp (by fun_prop)
  have hv (s : ℝ) : Continuous (fun x : ℝ => φ (s + x * I)) :=
    hφ.comp (by fun_prop)
  have hinvh (s : ℝ) (hs : s ≠ 0) : Continuous (fun x : ℝ => ((x : ℂ) + s * I)⁻¹) := by
    apply Continuous.inv₀ (by fun_prop)
    intro x h
    exact hs (by simpa using congrArg Complex.im h)
  have hinvv (s : ℝ) (hs : s ≠ 0) : Continuous (fun x : ℝ => ((s : ℂ) + x * I)⁻¹) := by
    apply Continuous.inv₀ (by fun_prop)
    intro x h
    exact hs (by simpa using congrArg Complex.re h)
  simp only [div_eq_mul_inv]
  exact ⟨((hh (-r)).mul (hinvh (-r) (neg_ne_zero.mpr hr))).intervalIntegrable _ _,
    ((hh r).mul (hinvh r hr)).intervalIntegrable _ _,
    ((hv r).mul (hinvv r hr)).intervalIntegrable _ _,
    ((hv (-r)).mul (hinvv (-r) (neg_ne_zero.mpr hr))).intervalIntegrable _ _⟩

/-- Subtracting the exact constant-kernel term leaves the explicit error integrand. -/
theorem squareBoundaryIntegral_div_sub {r : ℝ} (hr : 0 < r) {φ : ℂ → ℂ}
    (hφ : SquareBoundaryIntegrable r (fun z => φ z / z)) (c : ℂ) :
    squareBoundaryIntegral r (fun z => φ z / z) - (2 * Real.pi * I) * c =
      squareBoundaryIntegral r (fun z => (φ z - c) / z) := by
  have hi := squareBoundaryIntegrable_inv hr.ne'
  have hc : SquareBoundaryIntegrable r (fun z => c * z⁻¹) :=
    ⟨hi.1.const_mul c, hi.2.1.const_mul c, hi.2.2.1.const_mul c,
      hi.2.2.2.const_mul c⟩
  rw [show (fun z => (φ z - c) / z) =
      (fun z => φ z / z - c * z⁻¹) from by ext z; simp only [div_eq_mul_inv, sub_mul],
    squareBoundaryIntegral_sub hφ hc, squareBoundaryIntegral_const_mul,
    squareBoundaryIntegral_inv hr, mul_comm c]

/-- Uniform control of the numerator gives an explicit error bound for the Cauchy formula. -/
theorem norm_squareBoundaryIntegral_div_sub_le {r ε : ℝ} (hr : 0 < r)
    (hε : 0 ≤ ε) {φ : ℂ → ℂ}
    (hi : SquareBoundaryIntegrable r (fun z => φ z / z))
    (hφ : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ 2 * r → ‖φ z - φ 0‖ ≤ ε) :
    ‖squareBoundaryIntegral r (fun z => φ z / z) - (2 * Real.pi * I) * φ 0‖ ≤ 8 * ε := by
  rw [squareBoundaryIntegral_div_sub hr hi]
  exact norm_squareBoundaryIntegral_sub_div_le hr hε φ (φ 0) hφ

/-- Cauchy's small-square limit.  Edge integrability is required only eventually;
continuity of the numerator at the centre supplies the quantitative smallness. -/
theorem tendsto_squareBoundaryIntegral_div_of_eventually_integrable {φ : ℂ → ℂ}
    (hφ : ContinuousAt φ 0)
    (hi : ∀ᶠ r in 𝓝[>] (0 : ℝ), SquareBoundaryIntegrable r (fun z => φ z / z)) :
    Tendsto (fun r => squareBoundaryIntegral r (fun z => φ z / z))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 * Real.pi * I) * φ 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hφ (ε / 16) (by positivity)
  filter_upwards [hi, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < δ / 2 by positivity))]
    with r hir hr hrδ
  have hr' : 0 < r := hr
  have hrδ' : r < δ / 2 := hrδ
  have hb := norm_squareBoundaryIntegral_sub_div_le hr' (by positivity : 0 ≤ ε / 16)
    φ (φ 0) (fun z _ hz => by
      have hzδ : dist z 0 < δ := by rw [dist_zero_right]; linarith
      exact le_of_lt (by simpa only [dist_eq_norm] using hclose hzδ))
  rw [dist_eq_norm, squareBoundaryIntegral_div_sub hr' hir (φ 0)]
  exact hb.trans_lt (by linarith)

/-- In particular, every continuous numerator satisfies the shrinking-square formula. -/
theorem tendsto_squareBoundaryIntegral_div {φ : ℂ → ℂ} (hφ : Continuous φ) :
    Tendsto (fun r => squareBoundaryIntegral r (fun z => φ z / z))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 * Real.pi * I) * φ 0)) := by
  apply tendsto_squareBoundaryIntegral_div_of_eventually_integrable hφ.continuousAt
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact squareBoundaryIntegrable_div (ne_of_gt hr) hφ

/-- Local continuity suffices for all four quotient edges. -/
theorem squareBoundaryIntegrable_div_of_continuousOn {r R : ℝ} (hr : 0 < r)
    (hrR : 2 * r ≤ R) {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (Metric.closedBall 0 R)) :
    SquareBoundaryIntegrable r (fun z => φ z / z) := by
  have hh (s : ℝ) (hs : |s| = r) :
      ContinuousOn (fun x : ℝ => φ (x + s * I) / (x + s * I)) (uIcc (-r) r) := by
    have hmap : MapsTo (fun x : ℝ => (x : ℂ) + s * I) (uIcc (-r) r)
        (Metric.closedBall 0 R) := by
      intro x hx
      rw [uIcc_of_le (by linarith : -r ≤ r)] at hx
      have hb := square_edge_norm_bounds (abs_le.mpr hx) hs.le (Or.inr hs)
      simpa only [Metric.mem_closedBall, dist_zero_right] using hb.2.trans hrR
    exact (hφ.comp (by fun_prop) hmap).div (by fun_prop) (fun x _ h => by
      have : s = 0 := by simpa using congrArg Complex.im h
      rw [this, abs_zero] at hs
      linarith)
  have hv (s : ℝ) (hs : |s| = r) :
      ContinuousOn (fun x : ℝ => φ (s + x * I) / (s + x * I)) (uIcc (-r) r) := by
    have hmap : MapsTo (fun x : ℝ => (s : ℂ) + x * I) (uIcc (-r) r)
        (Metric.closedBall 0 R) := by
      intro x hx
      rw [uIcc_of_le (by linarith : -r ≤ r)] at hx
      have hb := square_edge_norm_bounds hs.le (abs_le.mpr hx) (Or.inl hs)
      simpa only [Metric.mem_closedBall, dist_zero_right] using hb.2.trans hrR
    exact (hφ.comp (by fun_prop) hmap).div (by fun_prop) (fun x _ h => by
      have : s = 0 := by simpa using congrArg Complex.re h
      rw [this, abs_zero] at hs
      linarith)
  exact ⟨(hh (-r) (by simp [hr.le])).intervalIntegrable,
    (hh r (abs_of_pos hr)).intervalIntegrable,
    (hv r (abs_of_pos hr)).intervalIntegrable,
    (hv (-r) (by simp [hr.le])).intervalIntegrable⟩

/-- The same limiting formula under continuity on any closed neighbourhood of zero. -/
theorem tendsto_squareBoundaryIntegral_div_of_continuousOn {R : ℝ} (hR : 0 < R)
    {φ : ℂ → ℂ} (hφ : ContinuousOn φ (Metric.closedBall 0 R)) :
    Tendsto (fun r => squareBoundaryIntegral r (fun z => φ z / z))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 * Real.pi * I) * φ 0)) := by
  apply tendsto_squareBoundaryIntegral_div_of_eventually_integrable
    (hφ.continuousAt (Metric.closedBall_mem_nhds 0 hR))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < R / 2 by positivity))] with r hr hrR
  have hrR' : r < R / 2 := hrR
  exact squareBoundaryIntegrable_div_of_continuousOn hr (by linarith) hφ

end ArithCoh.Archimedean
