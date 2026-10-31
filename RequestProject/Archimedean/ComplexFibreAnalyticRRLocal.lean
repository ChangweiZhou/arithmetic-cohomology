module

public import RequestProject.Archimedean.ChartHolomorphicTestStokes
public import RequestProject.Archimedean.ChartCauchyFundamentalIdentity
public import Mathlib.Analysis.Meromorphic.Order

/-!
# Local residue calculus in a chart (for analytic Riemann–Roch on `X_σ`)

For a test function `ψ` on an open `Ω ⊆ ℂ` with `ψ = 1` near `z₀`:

* `complexFibreRR_cauchyPompeiu`: `∫ (z - z₀)⁻¹ ∂̄ψ = -π ψ(z₀)` (the built Cauchy identity,
  translated to `z₀`);
* `complexFibreRR_removable`: a function holomorphic on `Ω \ {z₀}` with nonnegative
  meromorphic order at `z₀` agrees off `z₀` with a function holomorphic on `Ω`;
* `complexFibreRR_integral_ne_zero_of_order_eq_neg_one`: **the residue is detected by
  `∂̄ψ`**: if `G` is holomorphic on `Ω \ {z₀}` with a simple pole at `z₀`, then
  `∫ ∂̄ψ · G ≠ 0` (it is `-π` times the residue);
* `complexFibreRR_order_step` / `complexFibreRR_order_nonneg_of_integrals`: if `F` has order
  `≥ -m` at `z₀` and `∫ ∂̄ψ · (z - z₀)ⁿ F = 0` for all `n < m`, then `F` has order `≥ 0`.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff Distributions

namespace ArithCoh.Archimedean

/-- The Cauchy identity at an arbitrary centre. -/
theorem complexFibreRR_cauchyPompeiu {ψ : ℂ → ℂ} (hc : HasCompactSupport ψ)
    (hψ : ContDiff ℝ 1 ψ) (z₀ : ℂ) :
    (∫ z : ℂ, (z - z₀)⁻¹ * localDbar ψ z) = -(Real.pi : ℂ) * ψ z₀ := by
  let φ : ℂ → ℂ := fun w => ψ (w + z₀)
  have hφc : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.addRight z₀)
  have hφ : ContDiff ℝ 1 φ := hψ.comp (contDiff_id.add contDiff_const)
  have hloc : ∀ w, localDbar φ w = localDbar ψ (w + z₀) := by
    intro w
    unfold localDbar
    rw [show φ = fun x => ψ (x + z₀) from rfl, fderiv_comp_add_right]
  have h := complexInv_mul_localDbar_integral hφc hφ
  simp only [hloc, φ, zero_add] at h
  rw [← h, ← integral_add_right_eq_self (fun z : ℂ => (z - z₀)⁻¹ * localDbar ψ z) z₀]
  simp only [add_sub_cancel_right]

theorem complexFibreRR_cauchyPompeiu_integrable {ψ : ℂ → ℂ} (hc : HasCompactSupport ψ)
    (hψ : ContDiff ℝ 1 ψ) (z₀ : ℂ) :
    Integrable (fun z : ℂ => (z - z₀)⁻¹ * localDbar ψ z) := by
  let φ : ℂ → ℂ := fun w => ψ (w + z₀)
  have hφc : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.addRight z₀)
  have hφ : ContDiff ℝ 1 φ := hψ.comp (contDiff_id.add contDiff_const)
  have hloc : ∀ w, localDbar φ w = localDbar ψ (w + z₀) := by
    intro w
    unfold localDbar
    rw [show φ = fun x => ψ (x + z₀) from rfl, fderiv_comp_add_right]
  have h := (complexInv_mul_localDbar_integrable hφc hφ).comp_sub_right z₀
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [hloc, sub_add_cancel]

theorem complexFibreRR_order_sub_pow (z₀ : ℂ) (n : ℕ) :
    meromorphicOrderAt (fun w : ℂ => (w - z₀) ^ n) z₀ = (n : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (by fun_prop)]
  refine ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun w => ?_⟩
  simp [zpow_natCast]

/-- **Removable singularities.** -/
theorem complexFibreRR_removable {Ω : Set ℂ} (_hΩ : IsOpen Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    {F : ℂ → ℂ} (hF : ∀ w ∈ Ω, w ≠ z₀ → AnalyticAt ℂ F w) (hFm : MeromorphicAt F z₀)
    (ho : 0 ≤ meromorphicOrderAt F z₀) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G Ω ∧ ∀ w ∈ Ω, w ≠ z₀ → G w = F w := by
  classical
  -- an analytic function agreeing with `F` on a punctured neighbourhood
  obtain ⟨H, hH, hFH⟩ : ∃ H : ℂ → ℂ, AnalyticAt ℂ H z₀ ∧ F =ᶠ[𝓝[≠] z₀] H := by
    by_cases htop : meromorphicOrderAt F z₀ = ⊤
    · exact ⟨fun _ => 0, analyticAt_const, meromorphicOrderAt_eq_top_iff.mp htop⟩
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
      obtain ⟨g, hg, -, hFg⟩ := (meromorphicOrderAt_eq_int_iff hFm).mp hn.symm
      have hn0 : 0 ≤ n := by
        have := ho
        rw [← hn] at this
        exact_mod_cast this
      refine ⟨fun w => (w - z₀) ^ n.toNat * g w, (by fun_prop : AnalyticAt ℂ
        (fun w : ℂ => (w - z₀) ^ n.toNat) z₀).mul hg, ?_⟩
      filter_upwards [hFg] with w hw
      rw [hw, smul_eq_mul, ← Int.toNat_of_nonneg hn0, zpow_natCast, Int.toNat_natCast]
  refine ⟨Function.update F z₀ (H z₀), ?_, fun w _ hw => Function.update_of_ne hw _ _⟩
  intro w hw
  by_cases hwz : w = z₀
  · subst hwz
    refine hH.congr ?_
    filter_upwards [eventually_nhdsWithin_iff.mp hFH] with x hx
    by_cases hxz : x = w
    · subst hxz
      rw [Function.update_self]
    · rw [Function.update_of_ne hxz, hx hxz]
  · refine (hF w hw hwz).congr ?_
    filter_upwards [eventually_ne_nhds hwz] with x hx
    rw [Function.update_of_ne hx]

section Test

variable {Ω : Opens ℂ} (ψ : 𝓓(Ω, ℂ)) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω)
  (hψ1 : ∀ᶠ w in 𝓝 z₀, ψ w = 1)
include hz₀ hψ1

omit hz₀ in
theorem complexFibreRR_localDbar_eventually_zero : ∀ᶠ w in 𝓝 z₀, localDbar ψ w = 0 := by
  filter_upwards [hψ1.eventually_nhds] with y hy
  have hy' : (⇑ψ) =ᶠ[𝓝 y] fun _ => (1 : ℂ) := hy
  have hfd : fderiv ℝ (⇑ψ) y = 0 := by
    rw [hy'.fderiv_eq]
    exact fderiv_const_apply _
  simp only [localDbar, hfd, map_zero]

/-- **A simple pole is detected by `∂̄ψ`.** -/
theorem complexFibreRR_integral_ne_zero_of_order_eq_neg_one {G : ℂ → ℂ}
    (hG : ∀ w ∈ Ω, w ≠ z₀ → AnalyticAt ℂ G w) (hGm : MeromorphicAt G z₀)
    (ho : meromorphicOrderAt G z₀ = ((-1 : ℤ) : WithTop ℤ)) :
    (∫ w, localDbar ψ w * G w) ≠ 0 := by
  classical
  obtain ⟨g, hg, hg0, hGg⟩ := (meromorphicOrderAt_eq_int_iff hGm).mp ho
  set a := g z₀
  -- the regular part
  let H : ℂ → ℂ := fun w => G w - a * (w - z₀)⁻¹
  have hHreg : ∀ w ∈ (Ω : Set ℂ), w ≠ z₀ → AnalyticAt ℂ H w := fun w hw hwz =>
    (hG w hw hwz).sub (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv
      (sub_ne_zero.mpr hwz)))
  have hHm : MeromorphicAt H z₀ :=
    hGm.sub (analyticAt_const.meromorphicAt.mul ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv))
  have hHe : H =ᶠ[𝓝[≠] z₀] dslope g z₀ := by
    filter_upwards [hGg, self_mem_nhdsWithin] with w hw hwne
    have hwne' : w ≠ z₀ := hwne
    have hd : w - z₀ ≠ 0 := sub_ne_zero.mpr hwne'
    simp only [H, hw, dslope_of_ne _ hwne', slope_def_field, smul_eq_mul, zpow_neg, zpow_one]
    field_simp
    try rfl
  have hdsl : AnalyticAt ℂ (dslope g z₀) z₀ := by
    obtain ⟨P, hP⟩ := hg
    exact hP.has_fpower_series_dslope_fslope.analyticAt
  have hHo : 0 ≤ meromorphicOrderAt H z₀ := by
    rw [meromorphicOrderAt_congr hHe]
    exact hdsl.meromorphicOrderAt_nonneg
  obtain ⟨Hh, hHh, hHhe⟩ := complexFibreRR_removable Ω.isOpen hz₀ hHreg hHm hHo
  have h0 := (complexFibreRR_localDbar_eventually_zero ψ hψ1).self_of_nhds
  have hpt : (fun w => localDbar ψ w * G w) =
      fun w => a * ((w - z₀)⁻¹ * localDbar ψ w) + localDbar ψ w * Hh w := by
    funext w
    by_cases hw : w = z₀
    · subst hw
      simp only [h0, zero_mul, mul_zero, zero_add]
    · by_cases hwΩ : w ∈ (Ω : Set ℂ)
      · rw [hHhe w hwΩ hw]
        simp only [H]
        ring
      · have hz : localDbar ψ w = 0 := by
          change (chartDbar Ω ψ) w = 0
          exact image_eq_zero_of_notMem_tsupport
            (fun hs => hwΩ ((chartDbar Ω ψ).tsupport_subset hs))
        simp only [hz, zero_mul, mul_zero, add_zero]
  rw [hpt, integral_add ((complexFibreRR_cauchyPompeiu_integrable ψ.hasCompactSupport
      (ψ.contDiff.of_le (by simp)) z₀).const_mul a)
      (integrable_localDbar_test_mul_analytic ψ Hh hHh),
    integral_const_mul, complexFibreRR_cauchyPompeiu ψ.hasCompactSupport
      (ψ.contDiff.of_le (by simp)) z₀,
    integral_localDbar_test_mul_analytic_eq_zero ψ Hh hHh, hψ1.self_of_nhds]
  simp only [mul_one, add_zero]
  exact mul_ne_zero hg0 (neg_ne_zero.mpr (by exact_mod_cast Real.pi_ne_zero))

/-- **One step of the order bound.** -/
theorem complexFibreRR_order_step {F : ℂ → ℂ}
    (hF : ∀ w ∈ Ω, w ≠ z₀ → AnalyticAt ℂ F w) (hFm : MeromorphicAt F z₀) (k : ℕ)
    (hk : ((-((k : ℤ) + 1) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt F z₀)
    (hint : (∫ w, localDbar ψ w * ((w - z₀) ^ k * F w)) = 0) :
    ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt F z₀ := by
  by_contra hlt
  push_neg at hlt
  have htop : meromorphicOrderAt F z₀ ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
  rw [← hm] at hk hlt
  have hk' : -((k : ℤ) + 1) ≤ m := by exact_mod_cast hk
  have hlt' : m < -(k : ℤ) := by exact_mod_cast hlt
  have hm' : m = -((k : ℤ) + 1) := by omega
  have hpm : MeromorphicAt (fun w : ℂ => (w - z₀) ^ k) z₀ := by fun_prop
  have hGo : meromorphicOrderAt (fun w => (w - z₀) ^ k * F w) z₀ = ((-1 : ℤ) : WithTop ℤ) := by
    have := meromorphicOrderAt_mul hpm hFm
    change meromorphicOrderAt ((fun w : ℂ => (w - z₀) ^ k) * F) z₀ = _
    rw [this, complexFibreRR_order_sub_pow, ← hm, hm', ← WithTop.coe_add]
    congr 1
    ring
  apply complexFibreRR_integral_ne_zero_of_order_eq_neg_one ψ hz₀ hψ1
    (fun w hw hwz => (by fun_prop : AnalyticAt ℂ (fun w : ℂ => (w - z₀) ^ k) w).mul
      (hF w hw hwz)) (hpm.mul hFm) hGo hint

/-- **The order bound.** -/
theorem complexFibreRR_order_nonneg_of_integrals {F : ℂ → ℂ}
    (hF : ∀ w ∈ Ω, w ≠ z₀ → AnalyticAt ℂ F w) (hFm : MeromorphicAt F z₀) (m : ℕ)
    (hm : ((-(m : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt F z₀)
    (hint : ∀ n < m, (∫ w, localDbar ψ w * ((w - z₀) ^ n * F w)) = 0) :
    0 ≤ meromorphicOrderAt F z₀ := by
  induction m with
  | zero => simpa using hm
  | succ m ih =>
    exact ih (complexFibreRR_order_step ψ hz₀ hψ1 hF hFm m
      (by simpa [Nat.cast_succ] using hm) (hint m (Nat.lt_succ_self m)))
      (fun n hn => hint n (Nat.lt_succ_of_lt hn))

end Test

end ArithCoh.Archimedean
