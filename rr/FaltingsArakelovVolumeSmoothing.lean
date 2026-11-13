import RequestProject.Archimedean.ChartLogNormIntegrability
import RequestProject.Archimedean.ComplexFibreGreenSpectralExpansion
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! # T2-b. The smoothing step of Theorem 2 (arch lane, M14)

Faltings, *Calculus on arithmetic surfaces*, pp. 399–400 [p✓]. Kernels `K_n(P,Q)` with
a) `K_n ≥ 0`, b) `∫ K_n(P,Q) dμ_Q = 1`, c) support in the `1/n`-neighbourhood of the diagonal,
d) `sup K_n ≤ C n²`; `g̃_n = K_n * g * K_n`; then
* the **spectral step**: `Σ_{k≠l} g̃_n(P_k, P_l) ≤ (1/inf λ_m) Σ_k ∫ K_n(P_k, R)² dμ_R`;
* the **Claim**: `g ≤ (1-ε) g̃_n + ε + ε sup g` for `n` large;
* reduced to the **local inequality** in `ℂ`: for `n` large, `z, t` close,
  `(1-ε) ∫ log|z-w| K_n(w,t) dw ≥ -ε + log|z-t|`.

Proved here:
* `arakelovLogConvolution_lower`: the local inequality, for every `ε ∈ (0,1)`, `C ≥ 0`
  (there is `N` such that for all `n ≥ N`, all kernels with a)–d) at `t` and all
  `0 < |z-t| ≤ 2^{-1/ε}`). Both cases of the printed proof (`|z-t| ≥ 2/n`, `|z-t| < 2/n`).
* `arakelovGreenSmoothing_offDiagonal_le`: the spectral step on `X_σ` for an arbitrary area
  density, in operator form: for the HEAD Green operator `𝒢` (kernel `g`, see
  `arakelovScalarGreenOperator_kernel`) and ANY `v₁ … v_r ∈ L²(μ_A)` (e.g.
  `v_k = K_n(P_k, ·)`), `Σ_{k≠l} re⟪v_k, 𝒢 v_l⟫ ≤ γ⁻¹ Σ_k ‖v_k‖²`, with `γ > 0` a spectral gap
  (`γ ≤ λ_m` for every nonzero eigenvalue). Here `⟪v_k, 𝒢 v_l⟫ = g̃_n(P_k, P_l)` when the
  kernels are real.

Named Props (NOT proved): `ArakelovSmoothingKernelFamily` is only a structure (the data a)–d));
the Claim on `X_σ` is `ArakelovSmoothingClaim`.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open ArithCoh.Archimedean
open scoped Topology InnerProductSpace
namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ### Integrability of `log |z - w|` -/

theorem arakelovLogNorm_integrableOn_ball (z : ℂ) (R : ℝ) :
    IntegrableOn (fun w : ℂ => Real.log ‖z - w‖) (ball z R) := by
  have h0 : IntegrableOn (fun x : ℂ => Real.log ‖x‖) (ball 0 R) := by
    have := (chartLogNorm_integrableOn_ball R).re
    simpa [chartLogNorm] using this
  have h1 : Integrable ((ball (0 : ℂ) R).indicator fun x : ℂ => Real.log ‖x‖) :=
    (integrable_indicator_iff measurableSet_ball).mpr h0
  have h2 := h1.comp_sub_left z
  rw [← integrable_indicator_iff measurableSet_ball]
  refine h2.congr (Eventually.of_forall fun w => ?_)
  simp only [Set.indicator, mem_ball, dist_eq_norm, sub_zero]
  rw [norm_sub_rev w z]

/-- A bounded measurable kernel vanishing off a closed ball can be integrated against
`log |z - w|`. -/
theorem arakelovLogNorm_mul_integrable (z t : ℂ) {r M : ℝ} (Kf : ℂ → ℝ)
    (hK : AEStronglyMeasurable Kf volume) (hK0 : ∀ w, 0 ≤ Kf w) (hKM : ∀ w, Kf w ≤ M)
    (hsupp : ∀ w, r ≤ ‖w - t‖ → Kf w = 0) :
    Integrable (fun w => Real.log ‖z - w‖ * Kf w) := by
  set R := ‖z - t‖ + |r| + 1
  have hI := (integrable_indicator_iff measurableSet_ball).mpr
    (arakelovLogNorm_integrableOn_ball z R)
  refine (hI.norm.const_mul M).mono' ?_ (Eventually.of_forall fun w => ?_)
  · exact ((Real.measurable_log.comp (measurable_const.sub measurable_id).norm).aestronglyMeasurable).mul hK
  · by_cases hw : r ≤ ‖w - t‖
    · rw [hsupp w hw, mul_zero, norm_zero]
      exact mul_nonneg ((hK0 w).trans (hKM w)) (norm_nonneg _)
    · push_neg at hw
      have hwb : w ∈ ball z R := by
        rw [mem_ball, dist_eq_norm]
        calc ‖w - z‖ ≤ ‖w - t‖ + ‖z - t‖ := by
              rw [show w - z = (w - t) - (z - t) by ring]; exact norm_sub_le _ _
          _ < R := by have := le_abs_self r; simp only [R]; linarith
      rw [Set.indicator_of_mem hwb, norm_mul, Real.norm_of_nonneg (hK0 w), mul_comm]
      exact mul_le_mul_of_nonneg_right (hKM w) (norm_nonneg _)

/-! ### The integral of `ρ / |z - w|` over the disc of radius `ρ` -/

theorem arakelovInvNorm_disc_integral (z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ w : ℂ, (Iio ρ).indicator (fun y => ρ / y) ‖z - w‖) =
      2 * (volume.real (ball (0 : ℂ) 1)) * ρ ^ 2 := by
  have htr : (∫ w : ℂ, (Iio ρ).indicator (fun y => ρ / y) ‖z - w‖) =
      ∫ w : ℂ, (Iio ρ).indicator (fun y => ρ / y) ‖w‖ :=
    integral_sub_left_eq_self (fun w => (Iio ρ).indicator (fun y => ρ / y) ‖w‖) volume z
  rw [htr, integral_fun_norm_addHaar volume (fun y => (Iio ρ).indicator (fun y => ρ / y) y),
    Complex.finrank_real_complex]
  have h1 : (∫ y in Ioi (0 : ℝ), y ^ (2 - 1) • (Iio ρ).indicator (fun y => ρ / y) y) =
      ∫ y in Ioi (0 : ℝ), (Iio ρ).indicator (fun _ => ρ) y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) < y := hy
    by_cases hyρ : y < ρ
    · rw [Set.indicator_of_mem (show y ∈ Iio ρ from hyρ),
        Set.indicator_of_mem (show y ∈ Iio ρ from hyρ), smul_eq_mul]
      field_simp
      norm_num
    · rw [Set.indicator_of_notMem (show y ∉ Iio ρ from hyρ),
        Set.indicator_of_notMem (show y ∉ Iio ρ from hyρ), smul_zero]
  rw [h1, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    setIntegral_const, Iio_inter_Ioi, Real.volume_real_Ioo_of_le hρ.le]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem arakelovInvNorm_disc_integrable (z : ℂ) (ρ : ℝ) :
    Integrable (fun w : ℂ => (Iio ρ).indicator (fun y => ρ / y) ‖z - w‖) := by
  have h0 : IntegrableOn (fun x : ℂ => ‖x⁻¹‖) (ball 0 ρ) := (complexInv_integrableOn_ball ρ).norm
  have h1 : Integrable ((ball (0 : ℂ) ρ).indicator fun x : ℂ => ρ * ‖x⁻¹‖) :=
    (integrable_indicator_iff measurableSet_ball).mpr (h0.const_mul ρ)
  refine (h1.comp_sub_left z).congr (Eventually.of_forall fun w => ?_)
  simp only [Set.indicator, mem_ball, dist_zero_right, mem_Iio, norm_inv]
  rw [div_eq_mul_inv]

/-! ### The local log-convolution inequality (p. 400) -/

/-- **T2-b, local inequality** (Faltings p. 400). For `0 < ε < 1` and `C ≥ 0` there is `N`
such that for every `n ≥ N`, every point `t`, every kernel `K` with `K ≥ 0`, `∫ K = 1`,
`K(w) = 0` for `|w - t| ≥ 1/n` and `K ≤ C n²`, and every `z` with `0 < |z - t| ≤ 2^{-1/ε}`:
`(1 - ε) ∫ log|z - w| K(w) dw ≥ -ε + log|z - t|`. -/
theorem arakelovLogConvolution_lower (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (C : ℝ) (hC : 0 ≤ C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (t z : ℂ) (Kf : ℂ → ℝ),
      AEStronglyMeasurable Kf volume → (∀ w, 0 ≤ Kf w) → (∫ w, Kf w) = 1 →
      (∀ w, 1 / (n : ℝ) ≤ ‖w - t‖ → Kf w = 0) → (∀ w, Kf w ≤ C * (n : ℝ) ^ 2) →
      z ≠ t → ‖z - t‖ ≤ (2 : ℝ) ^ (-1 / ε) →
      -ε + Real.log ‖z - t‖ ≤ (1 - ε) * ∫ w, Real.log ‖z - w‖ * Kf w := by
  set cB := volume.real (ball (0 : ℂ) 1)
  have hcB : 0 ≤ cB := measureReal_nonneg
  set B := 8 * C * cB
  have hB : 0 ≤ B := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.exp (B / ε))
  refine ⟨N, fun n hn t z Kf hKm hK0 hK1 hsupp hKC hzt hzt2 => ?_⟩
  have hn0 : (0 : ℝ) < n := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact this.trans_le (by exact_mod_cast hn)
  set ρ := ‖z - t‖
  have hρ : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr hzt)
  have hint := arakelovLogNorm_mul_integrable z t Kf hKm hK0 hKC hsupp
  have hKint : Integrable Kf := by
    by_contra h
    rw [integral_undef h] at hK1
    exact zero_ne_one hK1
  have hlogρ : Real.log ρ ≤ -(Real.log 2 / ε) := by
    have := Real.log_le_log hρ hzt2
    rw [Real.log_rpow two_pos] at this
    linarith [show -1 / ε * Real.log 2 = -(Real.log 2 / ε) by ring]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases le_or_gt (2 / (n : ℝ)) ρ with hA | hBcase
  · -- Case `|z - t| ≥ 2/n`: on the support `|z - w| ≥ |z - t| / 2`.
    have hpt : ∀ w, Real.log (ρ / 2) * Kf w ≤ Real.log ‖z - w‖ * Kf w := by
      intro w
      by_cases hw : 1 / (n : ℝ) ≤ ‖w - t‖
      · rw [hsupp w hw, mul_zero, mul_zero]
      · push_neg at hw
        apply mul_le_mul_of_nonneg_right _ (hK0 w)
        apply Real.log_le_log (by positivity)
        have h1 : ρ ≤ ‖z - w‖ + ‖w - t‖ := by
          calc ρ = ‖(z - w) + (w - t)‖ := by simp only [ρ]; ring_nf
            _ ≤ _ := norm_add_le _ _
        have h2 : 1 / (n : ℝ) ≤ ρ / 2 := by
          rw [div_le_iff₀ hn0] at hA ⊢; linarith
        linarith
    have hlow : Real.log (ρ / 2) ≤ ∫ w, Real.log ‖z - w‖ * Kf w := by
      have := integral_mono (hKint.const_mul (Real.log (ρ / 2))) hint hpt
      rwa [integral_const_mul, hK1, mul_one] at this
    rw [Real.log_div hρ.ne' two_ne_zero] at hlow
    have hε1' : 0 < 1 - ε := by linarith
    have hεl : ε * Real.log ρ ≤ -Real.log 2 := by
      have := mul_le_mul_of_nonneg_left hlogρ hε0.le
      rwa [mul_neg, mul_div_cancel₀ _ hε0.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_left hlow hε1'.le]
  · -- Case `|z - t| < 2/n`: compare with `ρ / |z - w|` on the disc of radius `ρ`.
    set Mn := C * (n : ℝ) ^ 2
    have hpt : ∀ w, Real.log ρ * Kf w - Mn * (Iio ρ).indicator (fun y => ρ / y) ‖z - w‖ ≤
        Real.log ‖z - w‖ * Kf w := by
      intro w
      by_cases hzw : z - w = 0
      · rw [hzw, norm_zero, Real.log_zero, zero_mul,
          Set.indicator_of_mem (show (0 : ℝ) ∈ Iio ρ from hρ), div_zero, mul_zero, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [div_pos hlog2 hε0]) (hK0 w)
      have hsplit : Real.log ‖z - w‖ * Kf w =
          Real.log ρ * Kf w + Real.log (‖z - w‖ / ρ) * Kf w := by
        rw [Real.log_div (norm_ne_zero_iff.mpr hzw) hρ.ne']; ring
      rw [hsplit]
      have : -(Mn * (Iio ρ).indicator (fun y => ρ / y) ‖z - w‖) ≤
          Real.log (‖z - w‖ / ρ) * Kf w := by
        by_cases hw : ‖z - w‖ < ρ
        · rw [Set.indicator_of_mem (show ‖z - w‖ ∈ Iio ρ from hw)]
          have hx0 : 0 ≤ ‖z - w‖ / ρ := by positivity
          have hl : -(‖z - w‖ / ρ)⁻¹ ≤ Real.log (‖z - w‖ / ρ) := Real.neg_inv_le_log hx0
          have hlneg : Real.log (‖z - w‖ / ρ) ≤ 0 :=
            Real.log_nonpos hx0 (by rw [div_le_one hρ]; exact hw.le)
          rw [inv_div] at hl
          calc -(Mn * (ρ / ‖z - w‖)) ≤ Real.log (‖z - w‖ / ρ) * Mn := by nlinarith [hKC w, hK0 w]
            _ ≤ Real.log (‖z - w‖ / ρ) * Kf w := mul_le_mul_of_nonpos_left (hKC w) hlneg
        · rw [Set.indicator_of_notMem (show ‖z - w‖ ∉ Iio ρ from hw), mul_zero, neg_zero]
          push_neg at hw
          exact mul_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)) (hK0 w)
      linarith
    have hlowint : Integrable (fun w => Real.log ρ * Kf w -
        Mn * (Iio ρ).indicator (fun y => ρ / y) ‖z - w‖) :=
      (hKint.const_mul _).sub ((arakelovInvNorm_disc_integrable z ρ).const_mul _)
    have hlow := integral_mono hlowint hint hpt
    rw [integral_sub (hKint.const_mul _) ((arakelovInvNorm_disc_integrable z ρ).const_mul _),
      integral_const_mul, integral_const_mul, hK1, mul_one, arakelovInvNorm_disc_integral z hρ] at hlow
    have hnρ : (n : ℝ) * ρ < 2 := by
      have := (lt_div_iff₀ hn0).mp hBcase; linarith
    have hMn : Mn * (2 * cB * ρ ^ 2) ≤ B := by
      have : (n : ℝ) ^ 2 * ρ ^ 2 ≤ 4 := by nlinarith [mul_pos hn0 hρ]
      simp only [Mn, B]
      nlinarith [mul_nonneg hC hcB]
    have hlow' : Real.log ρ - B ≤ ∫ w, Real.log ‖z - w‖ * Kf w := by linarith
    -- `-log ρ > log (n/2) ≥ B/ε`
    have hn2 : 2 * Real.exp (B / ε) < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
    have hlogn : B / ε < -Real.log ρ := by
      have h1 : Real.exp (B / ε) < (n : ℝ) / 2 := by linarith
      have h2 : B / ε < Real.log ((n : ℝ) / 2) := by
        rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]; exact h1
      have h3 : Real.log ρ < Real.log (2 / (n : ℝ)) := Real.log_lt_log hρ hBcase
      rw [Real.log_div two_ne_zero hn0.ne'] at h3
      rw [Real.log_div hn0.ne' two_ne_zero] at h2
      linarith
    have hεB : B < ε * -Real.log ρ := by rwa [div_lt_iff₀' hε0] at hlogn
    have hε1' : 0 < 1 - ε := by linarith
    nlinarith

/-! ### The spectral step on `X_σ` and the Claim -/

section Surface
open AlgebraicGeometry CategoryTheory NumberField ArithCoh.Curves
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovSmoothingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovSmoothingPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance arakelovSmoothingPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "Pt" => ComplexRationalPoint C σ
local notation "μA" => complexFibreGlobalAreaMeasure C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) P A
local notation "E" => Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) P A)
local notation "𝒢" => arakelovScalarGreenOperator C σ hSmooth P A

/-- **T2-b, spectral step** (p. 399): with `γ > 0` a spectral gap of `Δ_F` (so `γ⁻¹` plays the
role of `1/inf λ_m`), for every finite family `v₁, …, v_r ∈ L²(μ_A)`,
`Σ_{k≠l} re⟪v_k, 𝒢 v_l⟫ ≤ γ⁻¹ Σ_k ‖v_k‖²`. For `v_k = K_n(P_k, ·)` (real), `⟪v_k, 𝒢 v_l⟫` is
`g̃_n(P_k, P_l) = (K_n * g * K_n)(P_k, P_l)` and `‖v_k‖² = ∫ K_n(P_k, R)² dμ_R`: the
smoothed Green sum grows linearly in `r`. -/
theorem arakelovGreenSmoothing_offDiagonal_le :
    ∃ γ : ℝ, 0 < γ ∧ (∀ a : ArakelovScalarIndex C σ hSmooth P A,
        arakelovFaltingsEigenvalue C σ hSmooth P A a = 0 ∨
          γ ≤ arakelovFaltingsEigenvalue C σ hSmooth P A a) ∧
      ∀ (r : ℕ) (v : Fin r → E),
        (∑ k, ∑ l ∈ Finset.univ.erase k, (⟪v k, 𝒢 (v l)⟫_ℂ).re) ≤ γ⁻¹ * ∑ k, ‖v k‖ ^ 2 := by
  obtain ⟨γ, hγ, hgap⟩ := arakelovFaltingsSpectralGap C σ hSmooth P A
  refine ⟨γ, hγ, hgap, fun r v => ?_⟩
  have hb := arakelovScalarGreenOperator_form_bounds C σ hSmooth P A hγ hgap
  have h := arakelovOffDiagonal_sum_le (-𝒢) (c := γ⁻¹)
    (fun x => by simpa using (hb x).1) (fun x => by simpa using (hb x).2) v
  simpa using h

/-- The data a)–d) of p. 399: kernels `K_n` on `X_σ × X_σ` for a metric `d` defining the
topology. -/
structure ArakelovSmoothingKernelFamily where
  d : Pt → Pt → ℝ
  nhds_basis : ∀ p : Pt, (𝓝 p).HasBasis (fun ρ : ℝ => 0 < ρ) (fun ρ => {q | d p q < ρ})
  bound : ℝ
  kernel : ℕ → Pt → Pt → ℝ
  measurable : ∀ n p, Measurable (kernel n p)
  nonneg : ∀ n p q, 0 ≤ kernel n p q
  mass : ∀ n p, (∫ q, kernel n p q ∂μA) = 1
  support : ∀ (n : ℕ) p q, 1 / ((n : ℝ) + 1) ≤ d p q → kernel n p q = 0
  sup_le : ∀ (n : ℕ) p q, kernel n p q ≤ bound * ((n : ℝ) + 1) ^ 2

/-- **Named Prop (NOT proved): the Claim of p. 400** for a kernel family: with
`g = log G_A` and `g̃_n = K_n * g * K_n`, for every `ε > 0` and every upper bound `M` of `g`,
eventually `g(P,Q) ≤ (1-ε) g̃_n(P,Q) + ε + ε M` for all `P ≠ Q`. -/
def ArakelovSmoothingClaim (hConnected : PreconnectedSpace Pt)
    (Kn : ArakelovSmoothingKernelFamily C σ hSmooth P A) : Prop :=
  ∀ (ε M : ℝ), 0 < ε →
    (∀ p q : Pt, p ≠ q → Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q) ≤ M) →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p q : Pt, p ≠ q →
      Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q) ≤
        (1 - ε) * (∫ x, ∫ y, Kn.kernel n p x *
            (arakelovGreenKernel C σ hSmooth P A hConnected x y).re * Kn.kernel n q y ∂μA ∂μA) +
          ε + ε * M

end Surface

end ArithCoh.Faltings.RiemannRochConstruction
