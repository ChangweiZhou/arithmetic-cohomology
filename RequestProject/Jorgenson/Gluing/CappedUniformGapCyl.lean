module

public import RequestProject.Jorgenson.Gluing.CappedUniformGapMode

/-!
# The cap-side Poincaré inequality in cylinder coordinates (uniform gap, capped side, (A))

On the cap + cylinder `[s₀, S] × S¹` of the matched capped base (`s = log |z|`, conformal factor
`φ = capPhi δ`, `δ = capRadius L`), in the unitary NS frame `G = e^{-φ/2} g` (`g` the coefficient
in `(dζ)^{1/2}`, `ζ = log z`), the spin energy and mass are

* `capCylEnergy δ s₀ S G Gs Gθ = ∫∫ ¼ |G_s + (φ'/2) G + i G_θ|²`,
* `capCylMass δ s₀ S G = ∫∫ e^{2φ} |G|²`.

Mode by mode (`cylMode`, `ν = n + ½`) these are `¼ ∫ |gₙ' − w gₙ|²`, `w = ν − φ'/2`
(`capCyl_coeff`), and `∫ e^{2φ} |gₙ|²`; Parseval in `θ` and dominated convergence in `s`
(`hasSum_integral_of_slices`) give `capCyl_hasSum_energy`, `capCyl_hasSum_mass`. With the mode
inequalities of `CappedUniformGapMode`:

* **`capCyl_poincare`**: if `G` vanishes on the outer circle `s = S`, then for every `c ∈ ℂ`
  `(1/64) capCylMass ≤ capCylEnergy + (1/32) ∫ |e^{-iθ/2} G(s₀, θ) − c|² dθ`.
  The constants are absolute (uniform in `δ`, i.e. in the cap length, and in `s₀`, `S`).
  The error term only involves the modes `ν ≤ −½` at the inner circle (the modes `ν ≥ ½` pay
  through the Lichnerowicz potential, `capPotential_ge`); `c` absorbs the mode `ν = ½`.
* **`capCyl_poincare_tip`**: if moreover the inner-circle error tends to `0` as `s₀ → −∞` (true
  for a section smooth at the cap tip: there `e^{-iθ/2} G(s, θ) = e^{(s−φ)/2} f(e^{s+iθ})` with
  `f` the coefficient in `(dz)^{1/2}`, continuous at `0`, `c(s) = e^{(s−φ)/2} f(0)`), and the
  energies are bounded by `E`, then `(1/64) capCylMass δ s₀ S G ≤ E` for every `s₀ ≤ S`:
  **the cap-side Poincaré inequality, gap `1/64`, uniform in the cap length**, with no boundary
  condition at the tip.
-/

@[expose] public noncomputable section

open scoped Real Topology Interval InnerProductSpace
open Set MeasureTheory Filter intervalIntegral

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.UniformGap

open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.NeckTrace

/-- The cap-side spin energy in cylinder coordinates. -/
def capCylEnergy (δ s₀ S : ℝ) (G Gs Gθ : ℝ → ℝ → ℂ) : ℝ :=
  ∫ s in s₀..S, ∫ θ in -π..π,
    1 / 4 * ‖Gs s θ + ((capPhiD δ s / 2 : ℝ) : ℂ) * G s θ + Complex.I * Gθ s θ‖ ^ 2

/-- The cap-side mass in cylinder coordinates. -/
def capCylMass (δ s₀ S : ℝ) (G : ℝ → ℝ → ℂ) : ℝ :=
  ∫ s in s₀..S, ∫ θ in -π..π, Real.exp (2 * capPhi δ s) * ‖G s θ‖ ^ 2

/-! ### Integrating slice-wise `HasSum`s -/

/-- Dominated convergence for nonnegative continuous slice series. -/
theorem hasSum_integral_of_slices {a b s₀ S : ℝ} (h : s₀ ≤ S) (hI : Icc s₀ S ⊆ Ioo a b)
    {Fn : ℤ → ℝ → ℝ} {f : ℝ → ℝ} (hcF : ∀ n, ContinuousOn (Fn n) (Ioo a b))
    (hnn : ∀ n t, t ∈ Ioo a b → 0 ≤ Fn n t) (hcf : ContinuousOn f (Ioo a b))
    (hsum : ∀ t ∈ Ioo a b, HasSum (fun n => Fn n t) (f t)) :
    HasSum (fun n => ∫ t in s₀..S, Fn n t) (∫ t in s₀..S, f t) := by
  have hI' : Ι s₀ S ⊆ Ioo a b :=
    uIoc_subset_uIcc.trans ((uIcc_of_le h).symm ▸ hI)
  exact intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) Fn
    (fun n => ((hcF n).mono hI').aestronglyMeasurable measurableSet_uIoc)
    (fun n => Eventually.of_forall fun t ht => (Real.norm_of_nonneg (hnn n t (hI' ht))).le)
    (Eventually.of_forall fun t ht => (hsum t (hI' ht)).summable)
    (by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le h]
      exact (hcf.mono hI).congr fun t ht => (hsum t (hI ht)).tsum_eq)
    (Eventually.of_forall fun t ht => hsum t (hI' ht))

/-! ### The slices -/

section Slices

variable {a b : ℝ} {G Gs Gθ : ℝ → ℝ → ℂ} (hG : CylinderC1 (1 / 2) a b G Gs Gθ)
include hG

/-- The mode of `e^{-iθ/2}(G_s + c G + i G_θ)` is `gₙ' − (n + ½ − c) gₙ`. -/
theorem capCyl_coeff {s : ℝ} (hs : s ∈ Ioo a b) (c : ℝ) (n : ℤ) :
    fourierCoeffOn neg_pi_lt_pi
        (fun θ => untwist (1 / 2) θ * (Gs s θ + (c : ℂ) * G s θ + Complex.I * Gθ s θ)) n =
      cylMode (1 / 2) Gs n s - ((((n : ℝ) + 1 / 2 - c : ℝ)) : ℂ) * cylMode (1 / 2) G n s := by
  have hGc := continuous_slice hG.cont hs
  have hGsc := continuous_slice hG.cont_s hs
  have hGθc := continuous_slice hG.cont_θ hs
  have hu := continuous_untwist (1 / 2)
  have e : (fun θ => untwist (1 / 2) θ * (Gs s θ + (c : ℂ) * G s θ + Complex.I * Gθ s θ)) =
      fun θ => untwist (1 / 2) θ * (Gs s θ + Complex.I * Gθ s θ) +
        (c : ℂ) * (untwist (1 / 2) θ * G s θ) := by
    funext θ; ring
  rw [e, NeckTrace.fourierCoeffOn_add'
      (k₁ := fun θ => untwist (1 / 2) θ * (Gs s θ + Complex.I * Gθ s θ))
      (k₂ := fun θ => (c : ℂ) * (untwist (1 / 2) θ * G s θ))
      (hu.mul (hGsc.add (continuous_const.mul hGθc)))
      (continuous_const.mul (hu.mul hGc)),
    NeckTrace.fourierCoeffOn_const_mul', cylMode_dbar hG hs]
  unfold cylMode
  push_cast
  ring

theorem capCyl_slice_energy {δ s : ℝ} (hs : s ∈ Ioo a b) :
    HasSum (fun n : ℤ => 1 / 4 * ‖cylMode (1 / 2) Gs n s -
        ((capModeW δ ((n : ℝ) + 1 / 2) s : ℝ) : ℂ) * cylMode (1 / 2) G n s‖ ^ 2)
      ((2 * π)⁻¹ * ∫ θ in -π..π,
        1 / 4 * ‖Gs s θ + ((capPhiD δ s / 2 : ℝ) : ℂ) * G s θ + Complex.I * Gθ s θ‖ ^ 2) := by
  have hGc := continuous_slice hG.cont hs
  have hGsc := continuous_slice hG.cont_s hs
  have hGθc := continuous_slice hG.cont_θ hs
  have hu := continuous_untwist (1 / 2)
  have hk : Continuous fun θ => untwist (1 / 2) θ *
      (Gs s θ + ((capPhiD δ s / 2 : ℝ) : ℂ) * G s θ + Complex.I * Gθ s θ) :=
    hu.mul ((hGsc.add (continuous_const.mul hGc)).add (continuous_const.mul hGθc))
  have h1 := (hasSum_sq_fourierCoeffOn' hk).mul_left (1 / 4)
  simp only [capCyl_coeff hG hs, norm_mul, norm_untwist, one_mul] at h1
  have e : ∀ n : ℤ, ((n : ℝ) + 1 / 2 - capPhiD δ s / 2) = capModeW δ ((n : ℝ) + 1 / 2) s :=
    fun n => by simp only [capModeW]
  simp only [e] at h1
  convert h1 using 1
  rw [intervalIntegral.integral_const_mul]
  ring

theorem capCyl_slice_mass {δ s : ℝ} (hs : s ∈ Ioo a b) :
    HasSum (fun n : ℤ => Real.exp (2 * capPhi δ s) * ‖cylMode (1 / 2) G n s‖ ^ 2)
      ((2 * π)⁻¹ * ∫ θ in -π..π, Real.exp (2 * capPhi δ s) * ‖G s θ‖ ^ 2) := by
  have hGc := continuous_slice hG.cont hs
  have h2 := (hasSum_sq_fourierCoeffOn' (k := fun θ => untwist (1 / 2) θ * G s θ)
    ((continuous_untwist (1 / 2)).mul hGc)).mul_left
    (Real.exp (2 * capPhi δ s))
  simp only [norm_mul, norm_untwist, one_mul] at h2
  convert h2 using 1
  rw [intervalIntegral.integral_const_mul]
  ring

/-! ### Parseval for the cap energy and mass -/

variable {δ : ℝ} (hδ : 0 < δ) {s₀ S : ℝ} (h : s₀ ≤ S) (hI : Icc s₀ S ⊆ Ioo a b)
include hδ h hI

theorem capCyl_hasSum_energy :
    HasSum (fun n : ℤ => ∫ t in s₀..S, 1 / 4 * ‖cylMode (1 / 2) Gs n t -
        ((capModeW δ ((n : ℝ) + 1 / 2) t : ℝ) : ℂ) * cylMode (1 / 2) G n t‖ ^ 2)
      ((2 * π)⁻¹ * capCylEnergy δ s₀ S G Gs Gθ) := by
  have hW : ∀ n : ℤ, Continuous (capModeW δ ((n : ℝ) + 1 / 2)) :=
    fun n => capModeW_continuous hδ _
  have hD : Continuous fun s => ((capPhiD δ s / 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((capPhiD_contDiff hδ).continuous.div_const 2)
  have hcf : ContinuousOn (fun t => (2 * π)⁻¹ * ∫ θ in -π..π,
      1 / 4 * ‖Gs t θ + ((capPhiD δ t / 2 : ℝ) : ℂ) * G t θ + Complex.I * Gθ t θ‖ ^ 2)
      (Ioo a b) := by
    refine continuousOn_const.mul (continuousOn_intervalIntegral_param ?_ _ _)
    exact continuous_const.continuousOn.mul (((hG.cont_s.add
        ((hD.comp continuous_fst).continuousOn.mul hG.cont)).add
        (continuousOn_const.mul hG.cont_θ)).norm.pow 2)
  have key := hasSum_integral_of_slices h hI
    (Fn := fun n t => 1 / 4 * ‖cylMode (1 / 2) Gs n t -
        ((capModeW δ ((n : ℝ) + 1 / 2) t : ℝ) : ℂ) * cylMode (1 / 2) G n t‖ ^ 2)
    (fun n => continuousOn_const.mul (((continuousOn_cylMode hG.cont_s n).sub
      ((Complex.continuous_ofReal.comp (hW n)).continuousOn.mul
        (continuousOn_cylMode hG.cont n))).norm.pow 2))
    (fun n t _ => by positivity) hcf
    (fun t ht => capCyl_slice_energy hG ht)
  rw [intervalIntegral.integral_const_mul] at key
  exact key

theorem capCyl_hasSum_mass :
    HasSum (fun n : ℤ => ∫ t in s₀..S, Real.exp (2 * capPhi δ t) * ‖cylMode (1 / 2) G n t‖ ^ 2)
      ((2 * π)⁻¹ * capCylMass δ s₀ S G) := by
  have hE : Continuous fun s => Real.exp (2 * capPhi δ s) :=
    Real.continuous_exp.comp (continuous_const.mul (capPhi_continuous hδ))
  have hcf : ContinuousOn (fun t => (2 * π)⁻¹ * ∫ θ in -π..π,
      Real.exp (2 * capPhi δ t) * ‖G t θ‖ ^ 2) (Ioo a b) := by
    refine continuousOn_const.mul (continuousOn_intervalIntegral_param ?_ _ _)
    exact (hE.comp continuous_fst).continuousOn.mul (hG.cont.norm.pow 2)
  have key := hasSum_integral_of_slices h hI
    (Fn := fun n t => Real.exp (2 * capPhi δ t) * ‖cylMode (1 / 2) G n t‖ ^ 2)
    (fun n => hE.continuousOn.mul ((continuousOn_cylMode hG.cont n).norm.pow 2))
    (fun n t _ => by positivity) hcf
    (fun t ht => capCyl_slice_mass hG ht)
  rw [intervalIntegral.integral_const_mul] at key
  exact key

end Slices

/-! ### The inner-circle error -/

theorem fourierCoeffOn_const_eq_zero (c : ℂ) {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn neg_pi_lt_pi (fun _ : ℝ => c) n = 0 := by
  have h := NeckTrace.fourierCoeffOn_deriv_periodic (k := fun _ : ℝ => c) (k' := fun _ => 0)
    (fun θ => hasDerivAt_const θ c) continuous_const rfl n
  rw [NeckTrace.fourierCoeffOn_zero_fun] at h
  have hnc : (n : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
  exact (mul_eq_zero.mp h.symm).resolve_left hnc

theorem cylMode_eq_coeff_sub {G : ℝ → ℝ → ℂ} {s : ℝ} (hc : Continuous (G s)) (c : ℂ) {n : ℤ}
    (hn : n ≠ 0) :
    cylMode (1 / 2) G n s =
      fourierCoeffOn neg_pi_lt_pi (fun θ => untwist (1 / 2) θ * G s θ - c) n := by
  have e : (fun θ => untwist (1 / 2) θ * G s θ - c) =
      fun θ => untwist (1 / 2) θ * G s θ + (fun _ : ℝ => -c) θ := by
    funext θ; simp [sub_eq_add_neg]
  rw [e, NeckTrace.fourierCoeffOn_add' (k₁ := fun θ => untwist (1 / 2) θ * G s θ)
      (k₂ := fun _ => -c) ((continuous_untwist _).mul hc) continuous_const,
    fourierCoeffOn_const_eq_zero _ hn, add_zero]
  rfl

/-! ### The cap-side Poincaré inequality -/

section Poincare

variable {a b : ℝ} {G Gs Gθ : ℝ → ℝ → ℂ} (hG : CylinderC1 (1 / 2) a b G Gs Gθ)
  {δ : ℝ} (hδ : 0 < δ) {s₀ S : ℝ} (ha : a < s₀) (h : s₀ ≤ S) (hb : S < b)
include hG hδ ha h hb

theorem capCyl_mode_le (hzero : ∀ θ, G S θ = 0) (c : ℂ) (n : ℤ) :
    1 / 64 * ∫ t in s₀..S, Real.exp (2 * capPhi δ t) * ‖cylMode (1 / 2) G n t‖ ^ 2 ≤
      (∫ t in s₀..S, 1 / 4 * ‖cylMode (1 / 2) Gs n t -
          ((capModeW δ ((n : ℝ) + 1 / 2) t : ℝ) : ℂ) * cylMode (1 / 2) G n t‖ ^ 2) +
        1 / 32 * ‖fourierCoeffOn neg_pi_lt_pi
          (fun θ => untwist (1 / 2) θ * G s₀ θ - c) n‖ ^ 2 := by
  have hI : Icc s₀ S ⊆ Ioo a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hv : ∀ t ∈ Icc s₀ S, HasDerivAt (cylMode (1 / 2) G n) (cylMode (1 / 2) Gs n t) t :=
    fun t ht => hasDerivAt_cylMode hG n (hI ht)
  have hv' : ContinuousOn (cylMode (1 / 2) Gs n) (Icc s₀ S) :=
    (continuousOn_cylMode hG.cont_s n).mono hI
  have hS : cylMode (1 / 2) G n S = 0 := by
    unfold cylMode
    have : (fun θ => untwist (1 / 2) θ * G S θ) = fun _ => (0 : ℂ) := by
      funext θ; rw [hzero θ, mul_zero]
    rw [this]
    exact NeckTrace.fourierCoeffOn_zero_fun n
  have eE : (∫ t in s₀..S, 1 / 4 * ‖cylMode (1 / 2) Gs n t -
      ((capModeW δ ((n : ℝ) + 1 / 2) t : ℝ) : ℂ) * cylMode (1 / 2) G n t‖ ^ 2) =
      1 / 4 * ∫ t in s₀..S, ‖cylMode (1 / 2) Gs n t -
        ((capModeW δ ((n : ℝ) + 1 / 2) t : ℝ) : ℂ) * cylMode (1 / 2) G n t‖ ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  have hD0 : 0 ≤ ∫ t in s₀..S, ‖cylMode (1 / 2) Gs n t -
      ((capModeW δ ((n : ℝ) + 1 / 2) t : ℝ) : ℂ) * cylMode (1 / 2) G n t‖ ^ 2 :=
    integral_nonneg h fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ ‖fourierCoeffOn neg_pi_lt_pi
      (fun θ => untwist (1 / 2) θ * G s₀ θ - c) n‖ ^ 2 := sq_nonneg _
  rw [eE]
  rcases le_or_gt 0 n with hn | hn
  · have hν : (1 : ℝ) / 2 ≤ (n : ℝ) + 1 / 2 := by
      have : (0 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have key := capMode_pos_ge hδ h hv hv' hS hν
    have e1 : (∫ t in s₀..S, 1 / 16 * Real.exp (2 * capPhi δ t) *
        ‖cylMode (1 / 2) G n t‖ ^ 2) = 1 / 16 * ∫ t in s₀..S, Real.exp (2 * capPhi δ t) *
        ‖cylMode (1 / 2) G n t‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]; simp only [mul_assoc]
    rw [e1] at key
    nlinarith
  · have hν : (n : ℝ) + 1 / 2 ≤ -1 / 2 := by
      have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      linarith
    have key := capMode_neg_ge hδ h hv hv' hS hν
    rw [cylMode_eq_coeff_sub (continuous_slice hG.cont (hI ⟨le_rfl, h⟩)) c (by omega)] at key
    nlinarith

/-- **The cap-side Poincaré inequality** on `[s₀, S]`, `G = 0` on the outer circle:
`(1/64) capCylMass ≤ capCylEnergy + (1/32) ∫ |e^{-iθ/2} G(s₀, θ) − c|²`, for every `c`. -/
theorem capCyl_poincare (hzero : ∀ θ, G S θ = 0) (c : ℂ) :
    1 / 64 * capCylMass δ s₀ S G ≤ capCylEnergy δ s₀ S G Gs Gθ +
      1 / 32 * ∫ θ in -π..π, ‖untwist (1 / 2) θ * G s₀ θ - c‖ ^ 2 := by
  have hI : Icc s₀ S ⊆ Ioo a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have HE := capCyl_hasSum_energy hG hδ h hI
  have HM := capCyl_hasSum_mass hG hδ h hI
  have HB := hasSum_sq_fourierCoeffOn' (k := fun θ => untwist (1 / 2) θ * G s₀ θ - c)
    (((continuous_untwist (1 / 2)).mul (continuous_slice hG.cont (hI ⟨le_rfl, h⟩))).sub
      (continuous_const (y := c)))
  have key := hasSum_le (capCyl_mode_le hG hδ ha h hb hzero c) (HM.mul_left (1 / 64))
    (HE.add (HB.mul_left (1 / 32)))
  have hpi : 0 < (2 * π)⁻¹ := by positivity
  have e : 1 / 64 * ((2 * π)⁻¹ * capCylMass δ s₀ S G) = (2 * π)⁻¹ * (1 / 64 * capCylMass δ s₀ S G)
    := by ring
  have e' : (2 * π)⁻¹ * capCylEnergy δ s₀ S G Gs Gθ + 1 / 32 * ((2 * π)⁻¹ *
      ∫ θ in -π..π, ‖untwist (1 / 2) θ * G s₀ θ - c‖ ^ 2) = (2 * π)⁻¹ *
      (capCylEnergy δ s₀ S G Gs Gθ + 1 / 32 * ∫ θ in -π..π, ‖untwist (1 / 2) θ * G s₀ θ - c‖ ^ 2)
    := by ring
  rw [e, e'] at key
  exact le_of_mul_le_mul_left key hpi

end Poincare

/-! ### Letting the inner circle run into the tip -/

theorem capCylMass_mono {a b : ℝ} {G Gs Gθ : ℝ → ℝ → ℂ} (hG : CylinderC1 (1 / 2) a b G Gs Gθ)
    {δ : ℝ} (hδ : 0 < δ) {s₀ s₁ S : ℝ} (ha : a < s₀) (h01 : s₀ ≤ s₁) (h1 : s₁ ≤ S) (hb : S < b) :
    capCylMass δ s₁ S G ≤ capCylMass δ s₀ S G := by
  have hE : Continuous fun s => Real.exp (2 * capPhi δ s) :=
    Real.continuous_exp.comp (continuous_const.mul (capPhi_continuous hδ))
  have hK : ContinuousOn (fun s => ∫ θ in -π..π, Real.exp (2 * capPhi δ s) * ‖G s θ‖ ^ 2)
      (Ioo a b) := by
    refine continuousOn_intervalIntegral_param ?_ _ _
    exact (hE.comp continuous_fst).continuousOn.mul (hG.cont.norm.pow 2)
  have hii : ∀ {x y : ℝ}, a < x → x ≤ y → y < b → IntervalIntegrable
      (fun s => ∫ θ in -π..π, Real.exp (2 * capPhi δ s) * ‖G s θ‖ ^ 2) volume x y :=
    fun hx hxy hy => (hK.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).intervalIntegrable_of_Icc hxy
  unfold capCylMass
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii ha h01 (by linarith))
    (hii (by linarith) h1 hb)]
  have : 0 ≤ ∫ s in s₀..s₁, ∫ θ in -π..π, Real.exp (2 * capPhi δ s) * ‖G s θ‖ ^ 2 :=
    integral_nonneg h01 fun s _ => intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
      fun θ _ => by positivity
  linarith

/-- **The cap-side Poincaré inequality up to the tip.** If `G` is `CylinderC1` on
`(−∞, b) × ℝ`, vanishes on the outer circle `s = S`, its inner-circle error tends to `0` at the
tip, and the cap energies are bounded by `E`, then `(1/64) capCylMass δ s₁ S G ≤ E` for every
`s₁ ≤ S`. Uniform in `δ` (the cap length). -/
theorem capCyl_poincare_tip {b : ℝ} {G Gs Gθ : ℝ → ℝ → ℂ}
    (hG : ∀ a, CylinderC1 (1 / 2) a b G Gs Gθ) {δ : ℝ} (hδ : 0 < δ) {S : ℝ} (hb : S < b)
    (hzero : ∀ θ, G S θ = 0)
    (htip : ∃ c : ℝ → ℂ, Tendsto (fun s => ∫ θ in -π..π, ‖untwist (1 / 2) θ * G s θ - c s‖ ^ 2)
      atBot (𝓝 0))
    {E : ℝ} (hE : ∀ s₀ ≤ S, capCylEnergy δ s₀ S G Gs Gθ ≤ E) {s₁ : ℝ} (h1 : s₁ ≤ S) :
    1 / 64 * capCylMass δ s₁ S G ≤ E := by
  obtain ⟨c, hc⟩ := htip
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hev := (hc.eventually (gt_mem_nhds (show (0 : ℝ) < 32 * ε by linarith)))
  obtain ⟨N, hN⟩ := eventually_atBot.mp hev
  set s₀ := min N s₁
  have h01 : s₀ ≤ s₁ := min_le_right _ _
  have herr := hN s₀ (min_le_left _ _)
  have key := capCyl_poincare (hG (s₀ - 1)) hδ (by linarith) (h01.trans h1) hb hzero (c s₀)
  have hmono := capCylMass_mono (hG (s₀ - 1)) hδ (by linarith) h01 h1 hb
  have := hE s₀ (h01.trans h1)
  linarith

end ArithCoh.Jorgenson.Gluing.UniformGap
