module

public import RequestProject.Archimedean.ChartWeakDbarMultiplier

/-!
# Local division by a nonvanishing smooth cutoff

The actual completed cutoff identity is canceled by a smooth compact
localization of the reciprocal. The localized quotient is an actual L2 class;
the derivative identity is proved by differentiating `m * c = 1` locally.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter Metric
open scoped Distributions ContDiff Topology Convolution

namespace ArithCoh.Archimedean

/-- Changing a local weak right-hand side on a null set does not change the
actual distributional equation. -/
theorem ChartHasWeakDbarOn.congr_rhs_ae {u : ChartL2} {v w : ℂ → ℂ} {U : Set ℂ}
    (h : ChartHasWeakDbarOn u v U)
    (he : ∀ᵐ z ∂volume, z ∈ U → v z = w z) : ChartHasWeakDbarOn u w U := by
  intro t ht
  rw [← h t ht]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  by_cases hzt : t z = 0
  · simp only [hzt, mul_zero]
  · rw [hz (ht (subset_tsupport _ hzt))]

/-- A compact smooth multiplier gives a literal L2 product with its exact
almost-everywhere representative. -/
theorem exists_chartL2_eq_mul_smoothCompact (u : ChartL2) {m : ℂ → ℂ}
    (hm : ContDiff ℝ ∞ m) (hmc : HasCompactSupport m) :
    ∃ w : ChartL2, ∀ᵐ z ∂volume, w z = m z * u z := by
  let w := chartL2CompactMultiplier (tsupport m) hmc m hm.continuous.continuousOn u
  refine ⟨w, ?_⟩
  have hind : (tsupport m).indicator m = m := indicator_eq_self.mpr (subset_tsupport m)
  simpa only [hind] using coeFn_chartL2CompactMultiplier
    (tsupport m) hmc m hm.continuous.continuousOn u

/-- A local reciprocal has the exact cancellation derivative. -/
theorem localDbar_reciprocal_product_eq_zero {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    {c m : ℂ → ℂ} (hc : ContDiffOn ℝ ∞ c U) (hm : ContDiff ℝ ∞ m)
    (hne : ∀ z ∈ U, c z ≠ 0) (heq : EqOn m (fun z => (c z)⁻¹) V)
    {z : ℂ} (hz : z ∈ V) :
    localDbar m z * c z + m z * localDbar c z = 0 := by
  have he : (fun y => m y * c y) =ᶠ[𝓝 z] (fun _ => (1 : ℂ)) := by
    filter_upwards [hV.mem_nhds hz] with y hy
    rw [heq hy, inv_mul_cancel₀ (hne y (hVU hy))]
  have hd : localDbar (fun y => m y * c y) z = 0 := by
    unfold localDbar
    rw [he.fderiv_eq]
    simp
  rwa [localDbar_mul (hm.differentiable (by simp) z)
    ((hc.contDiffAt (hU.mem_nhds (hVU hz))).differentiableAt (by simp))] at hd

/-- The actual cutoff-error identity produces a local weak equation for a
localized quotient. This is the L2 division interface used before applying
regularity; no regularity of the input L2 class is assumed. -/
theorem ChartHasWeakDbarOn.exists_local_quotient_weak
    {u v : ChartL2} {U : Set ℂ} (hU : IsOpen U)
    (h : ChartHasWeakDbarOn u v U)
    {c q : ℂ → ℂ} (hc : ContDiffOn ℝ ∞ c U) (hne : ∀ z ∈ U, c z ≠ 0)
    (hcancel : ∀ᵐ z ∂volume, z ∈ U →
      c z * v z - localDbar c z * u z = c z ^ 2 * q z)
    {a : ℂ} (ha : a ∈ U) :
    ∃ r > 0, ball a r ⊆ U ∧ ∃ w : ChartL2,
      (∀ᵐ z ∂volume, z ∈ ball a r → w z = u z / c z) ∧
      ChartHasWeakDbarOn w q (ball a r) := by
  have hci : ContDiffOn ℝ ∞ (fun z => (c z)⁻¹) U := hc.inv hne
  obtain ⟨r, hr, hrU, m, hm, hmc, hmi⟩ :=
    exists_smoothCompactSupport_eqOn_ball hU ha hci
  obtain ⟨w, hw⟩ := exists_chartL2_eq_mul_smoothCompact u hm hmc
  have hwlocal : ∀ᵐ z ∂volume, z ∈ ball a r → w z = m z * u z := by
    filter_upwards [hw] with z hz
    exact fun _ => hz
  have hmult := (h.mono hrU).mul_of_ae_eq hm hwlocal
  have hcancel' : ∀ᵐ z ∂volume, z ∈ ball a r →
      m z * v z + localDbar m z * u z = q z := by
    filter_upwards [hcancel] with z hz
    intro hzr
    have hcn := hne z (hrU hzr)
    have hmc : m z * c z = 1 := by rw [hmi hzr, inv_mul_cancel₀ hcn]
    have hdm := localDbar_reciprocal_product_eq_zero hU isOpen_ball hrU hc hm hne hmi hzr
    apply mul_left_cancel₀ (pow_ne_zero 2 hcn)
    calc
      c z ^ 2 * (m z * v z + localDbar m z * u z) =
          (m z * c z) * (c z * v z - localDbar c z * u z) +
            (localDbar m z * c z + m z * localDbar c z) * (c z * u z) := by ring
      _ = c z ^ 2 * q z := by rw [hmc, hdm, one_mul, zero_mul, add_zero, hz (hrU hzr)]
  refine ⟨r, hr, hrU, w, ?_, hmult.congr_rhs_ae hcancel'⟩
  filter_upwards [hw] with z hz
  intro hzr
  rw [hz, hmi hzr, div_eq_mul_inv, mul_comm]

/-- With the homogeneous cutoff identity, the local quotient is genuinely
weakly holomorphic. The input is the actual L2 weak derivative pair. -/
theorem ChartHasWeakDbarOn.exists_local_quotient_weaklyHolomorphic
    {u v : ChartL2} {U : Set ℂ} (hU : IsOpen U)
    (h : ChartHasWeakDbarOn u v U)
    {c : ℂ → ℂ} (hc : ContDiffOn ℝ ∞ c U) (hne : ∀ z ∈ U, c z ≠ 0)
    (hcancel : ∀ᵐ z ∂volume, z ∈ U → c z * v z = localDbar c z * u z)
    {a : ℂ} (ha : a ∈ U) :
    ∃ r > 0, ball a r ⊆ U ∧ ∃ w : ChartL2,
      (∀ᵐ z ∂volume, z ∈ ball a r → w z = u z / c z) ∧
      ChartWeaklyHolomorphicOn w (ball a r) := by
  have hc0 : ∀ᵐ z ∂volume, z ∈ U →
      c z * v z - localDbar c z * u z = c z ^ 2 * (0 : ℂ) := by
    filter_upwards [hcancel] with z hz
    intro hzU
    rw [hz hzU, sub_self, mul_zero]
  obtain ⟨r, hr, hrU, w, hw, hweak⟩ := h.exists_local_quotient_weak hU hc hne hc0 ha
  refine ⟨r, hr, hrU, w, hw, ?_⟩
  intro t ht
  have he := hweak t ht
  simp only [mul_zero, zero_mul, integral_zero] at he
  exact neg_eq_zero.mp he.symm

/-- The actual canceled quotient has a holomorphic, smooth local
representative. This converts a completed cutoff equation into local
regularity of the underlying coefficient. -/
theorem ChartHasWeakDbarOn.exists_analytic_quotient_ae_eq_nhds
    {u v : ChartL2} {U : Set ℂ} (hU : IsOpen U)
    (h : ChartHasWeakDbarOn u v U)
    {c : ℂ → ℂ} (hc : ContDiffOn ℝ ∞ c U) (hne : ∀ z ∈ U, c z ≠ 0)
    (hcancel : ∀ᵐ z ∂volume, z ∈ U → c z * v z = localDbar c z * u z)
    {a : ℂ} (ha : a ∈ U) :
    ∃ r > 0, ball a r ⊆ U ∧ ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
      AnalyticOnNhd ℂ f (ball a r) ∧
      (∀ᵐ z ∂volume, z ∈ ball a r → f z = u z / c z) := by
  obtain ⟨R, hR, hRU, w, hw, hweak⟩ :=
    h.exists_local_quotient_weaklyHolomorphic hU hc hne hcancel ha
  obtain ⟨f, hf, hfa, hfw⟩ := hweak.exists_analytic_ae_eq_ball hR
  have hsub : ball a (R / 8) ⊆ ball a R := ball_subset_ball (by linarith)
  refine ⟨R / 8, by positivity, hsub.trans hRU, f, hf, hfa, ?_⟩
  filter_upwards [hw, hfw] with z hz hzf
  intro hzball
  exact (hzf hzball).trans (hz (hsub hzball))

/-- The same quotient construction preserves a smooth inhomogeneous right-
hand side and produces the actual pointwise dbar equation locally. -/
theorem ChartHasWeakDbarOn.exists_smooth_quotient_ae_eq_localDbar_nhds
    {u v : ChartL2} {U : Set ℂ} (hU : IsOpen U)
    (h : ChartHasWeakDbarOn u v U)
    {c q : ℂ → ℂ} (hc : ContDiffOn ℝ ∞ c U) (hne : ∀ z ∈ U, c z ≠ 0)
    (hq : ContDiffOn ℝ ∞ q U)
    (hcancel : ∀ᵐ z ∂volume, z ∈ U →
      c z * v z - localDbar c z * u z = c z ^ 2 * q z)
    {a : ℂ} (ha : a ∈ U) :
    ∃ r > 0, ball a r ⊆ U ∧ ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
      (∀ᵐ z ∂volume, z ∈ ball a r → f z = u z / c z) ∧
      EqOn (localDbar f) q (ball a r) := by
  obtain ⟨R, hR, hRU, w, hw, hweak⟩ :=
    h.exists_local_quotient_weak hU hc hne hcancel ha
  obtain ⟨r, hr, hrR, f, hf, hfw, hdf⟩ :=
    hweak.exists_contDiff_ae_eq_localDbar_eq_nhds isOpen_ball
      (hq.mono hRU) (mem_ball_self hR)
  refine ⟨r, hr, hrR.trans hRU, f, hf, ?_, hdf⟩
  filter_upwards [hw, hfw] with z hz hzf
  intro hzball
  exact (hzf hzball).trans (hz (hrR hzball))

/-- Direct adapter for a completed chart equation whose actual L2 right-hand
side equals a smooth weighted coefficient plus the genuine cutoff error.
Both identities are required only almost everywhere on the nonzero chart. -/
theorem ChartHasWeakDbar.exists_smooth_quotient_of_cutoff_error
    {u v : ChartL2} (h : ChartHasWeakDbar u v)
    {U : Set ℂ} (hU : IsOpen U) {c q e : ℂ → ℂ}
    (hc : ContDiffOn ℝ ∞ c U) (hne : ∀ z ∈ U, c z ≠ 0)
    (hq : ContDiffOn ℝ ∞ q U)
    (hrhs : ∀ᵐ z ∂volume, z ∈ U → v z = c z * q z + e z)
    (herr : ∀ᵐ z ∂volume, z ∈ U → c z * e z = localDbar c z * u z)
    {a : ℂ} (ha : a ∈ U) :
    ∃ r > 0, ball a r ⊆ U ∧ ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
      (∀ᵐ z ∂volume, z ∈ ball a r → f z = u z / c z) ∧
      EqOn (localDbar f) q (ball a r) := by
  have hcancel : ∀ᵐ z ∂volume, z ∈ U →
      c z * v z - localDbar c z * u z = c z ^ 2 * q z := by
    filter_upwards [hrhs, herr] with z hz he
    intro hzU
    rw [hz hzU, mul_add, he hzU]
    ring
  exact (h.on U).exists_smooth_quotient_ae_eq_localDbar_nhds hU hc hne hq hcancel ha

end ArithCoh.Archimedean
