module

public import RequestProject.Jorgenson.Gluing.CollarDtNFourier

/-!
# The NS neck has no small eigenvalues: the flat-cylinder Poincaré inequality (T6, (i))

On the flat NS cylinder `[0, L] × S¹` the modes are `ν ∈ ½ + ℤ`, so `|ν| ≥ ½`. For a mode profile
`g` vanishing at both ends (`g(0) = g(L) = 0`),

  `∫₀ᴸ |g' − ν g|² = ∫₀ᴸ |g'|² + ν² ∫₀ᴸ |g|²`   (the cross term is `−ν ∫ (|g|²)' = 0`),

so `ν² ∫|g|² ≤ ∫|g' − νg|²` (`mode_dirichlet_ge`). Without the boundary condition the bound fails
(`g = e^{νs}`), which is why the gap is a statement about **compactly supported** (or
Dirichlet) sections of the neck — the neck piece of an IMS localization.

Summing over modes with Parseval (`hasSum_modeEnergy`, at `μ = 0` and `μ = 1`):

* **`cylEnergy_poincare`**: if `G(0, ·) = G(L, ·) = 0` then
  `(1/16) · (cylEnergy 1 L − cylEnergy 0 L) ≤ cylEnergy 0 L`,

i.e. `(1/16) ∫∫ |G|² ≤ ∫∫ ¼ |G_s + iG_θ|²`: the NS neck gap `δ_neck = 1/16`, **independent of the
neck length `L`** (hence of `m`).
-/

@[expose] public noncomputable section

open scoped Real Topology Interval InnerProductSpace
open Set MeasureTheory Filter intervalIntegral

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.UniformGap

open ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### One mode -/

/-- `‖a − ν b‖² = ‖a‖² − 2ν ⟪b, a⟫ + ν² ‖b‖²` in `ℂ` (real inner product). -/
theorem norm_sub_real_mul_sq (a b : ℂ) (ν : ℝ) :
    ‖a - (ν : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ν * ⟪b, a⟫_ℝ + ν ^ 2 * ‖b‖ ^ 2 := by
  have e : (ν : ℂ) * b = ν • b := by rw [Complex.real_smul]
  rw [e, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm]
  ring

/-- **The Dirichlet mode inequality**: for `g` `C¹` on `[0, L]` with `g(0) = g(L) = 0`,
`ν² ∫₀ᴸ |g|² ≤ ∫₀ᴸ |g' − ν g|²`. -/
theorem mode_dirichlet_ge (ν : ℝ) {L : ℝ} (hL : 0 ≤ L) {g g' : ℝ → ℂ}
    (hd : ∀ t ∈ Icc 0 L, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc 0 L))
    (h0 : g 0 = 0) (h1 : g L = 0) :
    ν ^ 2 * ∫ t in (0 : ℝ)..L, ‖g t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..L, ‖g' t - (ν : ℂ) * g t‖ ^ 2 := by
  have hgc : ContinuousOn g (Icc 0 L) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hu : uIcc 0 L = Icc 0 L := uIcc_of_le hL
  have hii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 L) → IntervalIntegrable f volume 0 L :=
    fun hf => hf.intervalIntegrable_of_Icc hL
  have cA : ContinuousOn (fun t => ‖g' t‖ ^ 2) (Icc 0 L) := hg'.norm.pow 2
  have cB : ContinuousOn (fun t => ‖g t‖ ^ 2) (Icc 0 L) := hgc.norm.pow 2
  have cC : ContinuousOn (fun t => ⟪g t, g' t⟫_ℝ) (Icc 0 L) := hgc.inner hg'
  -- the cross term integrates to zero
  have hcross : ∫ t in (0 : ℝ)..L, 2 * ⟪g t, g' t⟫_ℝ = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun t => ‖g t‖ ^ 2)
      (fun t ht => (hd t (hu ▸ ht)).norm_sq) (hii (continuousOn_const.mul cC))]
    simp [h0, h1]
  have e : (fun t => ‖g' t - (ν : ℂ) * g t‖ ^ 2) =
      fun t => ‖g' t‖ ^ 2 - ν * (2 * ⟪g t, g' t⟫_ℝ) + ν ^ 2 * ‖g t‖ ^ 2 := by
    funext t; rw [norm_sub_real_mul_sq]; ring
  have iC : IntervalIntegrable (fun t => ν * (2 * ⟪g t, g' t⟫_ℝ)) volume 0 L :=
    hii (continuousOn_const.mul (continuousOn_const.mul cC))
  rw [e, integral_add ((hii cA).sub iC) ((hii cB).const_mul _), integral_sub (hii cA) iC,
    intervalIntegral.integral_const_mul, hcross, intervalIntegral.integral_const_mul]
  have : 0 ≤ ∫ t in (0 : ℝ)..L, ‖g' t‖ ^ 2 :=
    integral_nonneg hL fun t _ => sq_nonneg _
  linarith

/-- `|n + ½| ≥ ½`: `(n + ½)² ≥ ¼`. -/
theorem half_int_sq_ge (n : ℤ) : (1 : ℝ) / 4 ≤ ((n : ℝ) + 1 / 2) ^ 2 := by
  rcases le_or_gt 0 n with h | h
  · have : (0 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith
  · have h' : n ≤ -1 := by omega
    have : (n : ℝ) ≤ -1 := by exact_mod_cast h'
    nlinarith

/-! ### The cylinder -/

section Cylinder

variable {a b L : ℝ} {G Gs Gθ : ℝ → ℝ → ℂ} (hG : CylinderC1 (1 / 2) a b G Gs Gθ)
  (hL : 0 ≤ L) (ha : a < 0) (hb : L < b)
include hG hL ha hb

theorem cylMode_eq_zero_of_slice {s : ℝ} (hs : ∀ θ, G s θ = 0) (n : ℤ) :
    cylMode (1 / 2) G n s = 0 := by
  unfold cylMode
  have : (fun θ => untwist (1 / 2) θ * G s θ) = fun _ => (0 : ℂ) := by
    funext θ; rw [hs θ, mul_zero]
  rw [this]
  exact NeckTrace.fourierCoeffOn_zero_fun n

/-- **The flat NS cylinder Poincaré inequality.** If `G` vanishes on both boundary circles, then
`(1/16) ∫∫ |G|² ≤ ∫∫ ¼ |G_s + i G_θ|²`, written as
`(1/16) (cylEnergy 1 L − cylEnergy 0 L) ≤ cylEnergy 0 L`. The constant is independent of `L`. -/
theorem cylEnergy_poincare (h0 : ∀ θ, G 0 θ = 0) (h1 : ∀ θ, G L θ = 0) :
    1 / 16 * (cylEnergy 1 L G Gs Gθ - cylEnergy 0 L G Gs Gθ) ≤ cylEnergy 0 L G Gs Gθ := by
  have H0 := hasSum_modeEnergy hG hL ha hb (μ := 0) le_rfl
  have H1 := hasSum_modeEnergy hG hL ha hb (μ := 1) zero_le_one
  have Hm := H1.sub H0
  set M : ℤ → ℝ := fun n => ∫ t in (0 : ℝ)..L, ‖cylMode (1 / 2) G n t‖ ^ 2
  set D : ℤ → ℝ := fun n => ∫ t in (0 : ℝ)..L,
    ‖cylMode (1 / 2) Gs n t - (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * cylMode (1 / 2) G n t‖ ^ 2
  have eM : ∀ n : ℤ, modeEnergy ((n : ℝ) + 1 / 2) 1 L (cylMode (1 / 2) G n) (cylMode (1 / 2) Gs n) -
      modeEnergy ((n : ℝ) + 1 / 2) 0 L (cylMode (1 / 2) G n) (cylMode (1 / 2) Gs n) = M n := by
    intro n; simp only [modeEnergy, M]; ring
  have eD : ∀ n : ℤ, modeEnergy ((n : ℝ) + 1 / 2) 0 L (cylMode (1 / 2) G n)
      (cylMode (1 / 2) Gs n) = 1 / 4 * D n := by
    intro n; simp only [modeEnergy, D]; ring
  simp only [eM] at Hm
  simp only [eD] at H0
  have hab : Icc 0 L ⊆ Ioo a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hle : ∀ n : ℤ, 1 / 16 * M n ≤ 1 / 4 * D n := by
    intro n
    have hm := mode_dirichlet_ge ((n : ℝ) + 1 / 2) hL
      (fun t ht => hasDerivAt_cylMode hG n (hab ht))
      ((continuousOn_cylMode hG.cont_s n).mono hab)
      (cylMode_eq_zero_of_slice hG hL ha hb h0 n) (cylMode_eq_zero_of_slice hG hL ha hb h1 n)
    have hM0 : 0 ≤ M n := integral_nonneg hL fun t _ => sq_nonneg _
    have hq := half_int_sq_ge n
    have : 1 / 4 * M n ≤ ((n : ℝ) + 1 / 2) ^ 2 * M n := mul_le_mul_of_nonneg_right hq hM0
    change 1 / 16 * M n ≤ 1 / 4 * D n
    have hD : ((n : ℝ) + 1 / 2) ^ 2 * M n ≤ D n := hm
    linarith
  have key := hasSum_le hle (Hm.mul_left (1 / 16)) H0
  have hpi : 0 < (2 * π)⁻¹ := by positivity
  have : (2 * π)⁻¹ * (1 / 16 * (cylEnergy 1 L G Gs Gθ - cylEnergy 0 L G Gs Gθ)) ≤
      (2 * π)⁻¹ * cylEnergy 0 L G Gs Gθ := by
    have e : 1 / 16 * ((2 * π)⁻¹ * cylEnergy 1 L G Gs Gθ - (2 * π)⁻¹ * cylEnergy 0 L G Gs Gθ) =
        (2 * π)⁻¹ * (1 / 16 * (cylEnergy 1 L G Gs Gθ - cylEnergy 0 L G Gs Gθ)) := by ring
    rw [← e]; exact key
  exact le_of_mul_le_mul_left this hpi

end Cylinder

end ArithCoh.Jorgenson.Gluing.UniformGap
