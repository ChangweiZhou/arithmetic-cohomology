module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AreaSlitGreenW
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Green's theorem on the neck region, cut along the real axis

For a real positive parameter `τ = s` and neck branches `Hu` (on `HU τ`), `Hl` (on `HL τ`) of a
primitive of `ω.h`, equal on the negative real axis and differing by `κ` on the positive real
axis, the four half squares (`z`-square and `u`-square, `z = τ/u`, each cut along the real axis)
give (`neck_green_slit`)

  `rectBdry (pw) (z-square) + rectBdry (pw) (u-square) + conj κ ∫_{8s/3}^{3/8} η.h
     = 2i ∫_{NR} conj (ω.h) η.h`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex Metric MeasureTheory intervalIntegral
open scoped Interval ComplexConjugate

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero.Stokes

open scoped Classical in
/-- `(1 - bZ) Ψ` on an open set `D`, extended by zero. -/
def outerD (D : Set ℂ) (Ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z ∈ D then ((1 - bZ z : ℝ) : ℂ) * Ψ z else 0

/-- The points `u ≠ 0` with `τ/u ∈ D`. -/
def ND (τ : ℂ) (D : Set ℂ) : Set ℂ := {u | u ≠ 0 ∧ τ / u ∈ D}

open scoped Classical in
/-- `bZ Ψ` pulled back by `z = τ/u` as a `1`-form coefficient, extended by zero. -/
def innerD (τ : ℂ) (D : Set ℂ) (Ψ : ℂ → ℂ) (u : ℂ) : ℂ :=
  if u ∈ ND τ D then ((bZ (τ / u) : ℝ) : ℂ) * Ψ (τ / u) * (-(τ / u ^ 2)) else 0

theorem isOpen_ND (τ : ℂ) {D : Set ℂ} (hD : IsOpen D) : IsOpen (ND τ D) := by
  have h := (continuousOn_const.div continuousOn_id (fun u (hu : u ∈ {u : ℂ | u ≠ 0}) => hu)
    : ContinuousOn (fun u : ℂ => τ / u) {u | u ≠ 0}).isOpen_inter_preimage isOpen_ne hD
  convert h using 1

theorem outerD_eq_zero {D : Set ℂ} {Ψ : ℂ → ℂ} {z : ℂ} (hz : ‖z‖ < 1 / 5) : outerD D Ψ z = 0 := by
  unfold outerD
  split_ifs
  · rw [bZ_one hz.le]; simp
  · rfl

theorem innerD_eq_zero {τ : ℂ} {D : Set ℂ} {Ψ : ℂ → ℂ} {u : ℂ} (hu : ‖u‖ < 3 * ‖τ‖) :
    innerD τ D Ψ u = 0 := by
  unfold innerD
  split_ifs with h
  · have hup : 0 < ‖u‖ := norm_pos_iff.mpr h.1
    have : 1 / 3 ≤ ‖τ / u‖ := by rw [norm_div, le_div_iff₀ hup]; linarith
    rw [bZ_zero this]; simp
  · rfl

theorem contDiffOn_outerD {D : Set ℂ} (hD : IsOpen D) {Ψ : ℂ → ℂ} (hΨ : ContDiffOn ℝ 1 Ψ D) :
    ContDiffOn ℝ 1 (outerD D Ψ) (D ∪ ball 0 (1 / 5)) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases hA : z ∈ D
  · have he : outerD D Ψ =ᶠ[𝓝 z] fun z => ((1 - bZ z : ℝ) : ℂ) * Ψ z := by
      filter_upwards [hD.mem_nhds hA] with z' hz'
      rw [outerD, if_pos hz']
    exact ((ofRealCLM.contDiff.comp (contDiff_const.sub bZ.contDiff)).contDiffAt.mul
      ((hΨ z hA).contDiffAt (hD.mem_nhds hA))).congr_of_eventuallyEq he
  · have hb : z ∈ ball (0 : ℂ) (1 / 5) := hz.resolve_left hA
    have he : outerD D Ψ =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds hb] with z' hz'
      exact outerD_eq_zero (by simpa using hz')
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem contDiffOn_innerD {τ : ℂ} {D : Set ℂ} (hD : IsOpen D) {Ψ : ℂ → ℂ}
    (hΨ : ContDiffOn ℝ 1 Ψ D) : ContDiffOn ℝ 1 (innerD τ D Ψ) (ND τ D ∪ ball 0 (3 * ‖τ‖)) := by
  intro u hu
  apply ContDiffAt.contDiffWithinAt
  by_cases hN : u ∈ ND τ D
  · have he : innerD τ D Ψ =ᶠ[𝓝 u]
        fun u => ((bZ (τ / u) : ℝ) : ℂ) * Ψ (τ / u) * (-(τ / u ^ 2)) := by
      filter_upwards [(isOpen_ND τ hD).mem_nhds hN] with u' hu'
      rw [innerD, if_pos hu']
    have hφ : ContDiffAt ℝ 1 (fun v : ℂ => τ / v) u :=
      ((contDiffAt_const.div contDiffAt_id hN.1).restrict_scalars ℝ)
    have hψ : ContDiffAt ℝ 1 (fun v : ℂ => -(τ / v ^ 2)) u :=
      (((contDiffAt_const.div ((contDiff_id (𝕜 := ℂ)).pow 2).contDiffAt
        (pow_ne_zero 2 hN.1)).neg).restrict_scalars ℝ)
    have hΨφ : ContDiffAt ℝ 1 (fun v => Ψ (τ / v)) u :=
      ((hΨ _ hN.2).contDiffAt (hD.mem_nhds hN.2)).comp u hφ
    have hb : ContDiffAt ℝ 1 (fun v => ((bZ (τ / v) : ℝ) : ℂ)) u :=
      (ofRealCLM.contDiff.comp bZ.contDiff).contDiffAt.comp u hφ
    exact ((hb.mul hΨφ).mul hψ).congr_of_eventuallyEq he
  · have hb : u ∈ ball (0 : ℂ) (3 * ‖τ‖) := hu.resolve_left hN
    have he : innerD τ D Ψ =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds hb] with u' hu'
      exact innerD_eq_zero (by simpa using hu')
    exact contDiffAt_const.congr_of_eventuallyEq he

/-! ### Geometry for a real positive parameter -/

section Real

variable {s : ℝ} (hs : 0 < s) (hs16 : s < 1 / 16)

theorem div_real_re (u : ℂ) : ((s : ℂ) / u).re = s * u.re / normSq u := by
  simp [div_re]

theorem div_real_im (u : ℂ) : ((s : ℂ) / u).im = -(s * u.im) / normSq u := by
  simp [div_im]; ring

/-- The closed lower and upper halves of the neck square. -/
abbrev zLo : Set ℂ := Icc (-3 / 8 : ℝ) (3 / 8) ×ℂ Icc (-3 / 8 : ℝ) 0
abbrev zUp : Set ℂ := Icc (-3 / 8 : ℝ) (3 / 8) ×ℂ Icc (0 : ℝ) (3 / 8)

theorem zLo_subset_cSqZ : zLo ⊆ cSqZ := by
  intro z hz; rw [mem_reProdIm] at hz ⊢; exact ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
theorem zUp_subset_cSqZ : zUp ⊆ cSqZ := by
  intro z hz; rw [mem_reProdIm] at hz ⊢; exact ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩

include hs hs16 in
theorem mem_NA_of_cSqZ {z : ℂ} (hz : z ∈ cSqZ) (h : 1 / 5 ≤ ‖z‖) : z ∈ NA (s : ℂ) := by
  have := norm_le_of_cSqZ hz
  have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  exact ⟨by rw [sub_zero, hsn]; linarith, by rw [sub_zero]; linarith⟩

include hs hs16 in
theorem zLo_subset : zLo ⊆ HL (s : ℂ) ∪ ball 0 (1 / 5) := by
  intro z hz
  by_cases h : ‖z‖ < 1 / 5
  · exact Or.inr (by simpa using h)
  push_neg at h
  refine Or.inl ⟨mem_NA_of_cSqZ hs hs16 (zLo_subset_cSqZ hz) h, ?_⟩
  by_cases hr : z.re = 0
  · right
    rw [mem_reProdIm] at hz
    have him : z.im ≠ 0 := by
      intro hi; have : z = 0 := Complex.ext hr hi; rw [this, norm_zero] at h; linarith
    exact lt_of_le_of_ne hz.2.2 him
  · exact Or.inl hr

include hs hs16 in
theorem zUp_subset : zUp ⊆ HU (s : ℂ) ∪ ball 0 (1 / 5) := by
  intro z hz
  by_cases h : ‖z‖ < 1 / 5
  · exact Or.inr (by simpa using h)
  push_neg at h
  refine Or.inl ⟨mem_NA_of_cSqZ hs hs16 (zUp_subset_cSqZ hz) h, ?_⟩
  by_cases hr : z.re = 0
  · right
    rw [mem_reProdIm] at hz
    have him : z.im ≠ 0 := by
      intro hi; have : z = 0 := Complex.ext hr hi; rw [this, norm_zero] at h; linarith
    exact lt_of_le_of_ne hz.2.1 (Ne.symm him)
  · exact Or.inl hr

include hs hs16 in
theorem inv_mem_NA_of {u : ℂ} (hu : u ∈ cSqZ) (h : 3 * s ≤ ‖u‖) : (s : ℂ) / u ∈ NA (s : ℂ) := by
  have hn := norm_le_of_cSqZ hu
  have hup : 0 < ‖u‖ := by linarith
  have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  constructor <;> simp only [sub_zero, norm_div, hsn]
  · rw [lt_div_iff₀ hup]; nlinarith
  · rw [div_lt_iff₀ hup]; nlinarith

include hs hs16 in
theorem uLo_subset : zLo ⊆ ND (s : ℂ) (HU (s : ℂ)) ∪ ball 0 (3 * ‖(s : ℂ)‖) := by
  intro u hu
  have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  by_cases h : ‖u‖ < 3 * s
  · exact Or.inr (by rw [hsn]; simpa using h)
  push_neg at h
  have h0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at h; linarith
  refine Or.inl ⟨h0, inv_mem_NA_of hs hs16 (zLo_subset_cSqZ hu) h, ?_⟩
  have hn : 0 < normSq u := normSq_pos.mpr h0
  by_cases hr : u.re = 0
  · right
    rw [mem_reProdIm] at hu
    have him : u.im ≠ 0 := fun hi => h0 (Complex.ext hr hi)
    have him' : u.im < 0 := lt_of_le_of_ne hu.2.2 him
    rw [div_real_im]
    apply div_pos _ hn
    nlinarith
  · left
    rw [div_real_re]
    exact div_ne_zero (mul_ne_zero hs.ne' hr) hn.ne'

include hs hs16 in
theorem uUp_subset : zUp ⊆ ND (s : ℂ) (HL (s : ℂ)) ∪ ball 0 (3 * ‖(s : ℂ)‖) := by
  intro u hu
  have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  by_cases h : ‖u‖ < 3 * s
  · exact Or.inr (by rw [hsn]; simpa using h)
  push_neg at h
  have h0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at h; linarith
  refine Or.inl ⟨h0, inv_mem_NA_of hs hs16 (zUp_subset_cSqZ hu) h, ?_⟩
  have hn : 0 < normSq u := normSq_pos.mpr h0
  by_cases hr : u.re = 0
  · right
    rw [mem_reProdIm] at hu
    have him : u.im ≠ 0 := fun hi => h0 (Complex.ext hr hi)
    have him' : 0 < u.im := lt_of_le_of_ne hu.2.1 (Ne.symm him)
    rw [div_real_im]
    apply div_neg_of_neg_of_pos _ hn
    nlinarith
  · left
    rw [div_real_re]
    exact div_ne_zero (mul_ne_zero hs.ne' hr) hn.ne'

end Real

/-! ### Green on the cut neck -/

section NeckSlit

variable {s : ℝ} (hs : 0 < s) (hs16 : s < 1 / 16) (ω η : PlanarForm (s : ℂ)) {Hu Hl : ℂ → ℂ}
  {κ : ℂ} (hHu : ∀ z ∈ HU (s : ℂ), HasDerivAt Hu (ω.h z) z)
  (hHl : ∀ z ∈ HL (s : ℂ), HasDerivAt Hl (ω.h z) z)
  (hneg : ∀ z ∈ NA (s : ℂ), z.im = 0 → z.re < 0 → Hu z = Hl z)
  (hpos : ∀ z ∈ NA (s : ℂ), z.im = 0 → 0 < z.re → Hu z = Hl z + κ)

theorem ofReal_add_zero_mul_I (x : ℝ) : (x : ℂ) + ((0 : ℝ) : ℂ) * I = x := by simp

include hs hs16 in
/-- The line term of the outer parts. -/
theorem line_outer {Φu Φl : ℂ → ℂ}
    (hΦ : ∀ x : ℝ, x ∈ Icc (-3 / 8 : ℝ) (3 / 8) →
      Φu x - Φl x = if 0 < x then ((1 - bZ (x : ℂ) : ℝ) : ℂ) * conj κ * η.h x else 0)
    (hc : ContinuousOn (fun x : ℝ => Φu x - Φl x) (Icc (-3 / 8) (3 / 8)))
    (hhc : ContinuousOn (fun x : ℝ => η.h x) (Icc (8 * s / 3) (3 / 8))) :
    (∫ x : ℝ in (-3 / 8 : ℝ)..(3 / 8), (Φu x - Φl x)) =
      conj κ * ∫ x : ℝ in (8 * s / 3)..(3 / 8), ((1 - bZ (x : ℂ) : ℝ) : ℂ) * η.h x := by
  have i1 : IntervalIntegrable (fun x : ℝ => Φu x - Φl x) volume (-3 / 8) 0 :=
    (hc.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable
  have i2 : IntervalIntegrable (fun x : ℝ => Φu x - Φl x) volume 0 (3 / 8) :=
    (hc.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable
  rw [← integral_add_adjacent_intervals i1 i2]
  have z1 : (∫ x : ℝ in (-3 / 8 : ℝ)..0, (Φu x - Φl x)) = 0 := by
    rw [integral_congr (g := fun _ => (0 : ℂ)) (fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx
      rw [hΦ x ⟨hx.1, by linarith [hx.2]⟩, if_neg (not_lt.mpr hx.2)])]
    simp
  have e2 : (∫ x : ℝ in (0 : ℝ)..(3 / 8), (Φu x - Φl x)) =
      ∫ x : ℝ in (0 : ℝ)..(3 / 8), ((1 - bZ (x : ℂ) : ℝ) : ℂ) * conj κ * η.h x := by
    refine integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le (by norm_num)] at hx
    rw [hΦ x ⟨by linarith [hx.1], hx.2⟩, if_pos hx.1]
  have hs1 : 8 * s / 3 < 1 / 5 := by linarith
  have zero_part : ∀ x ∈ uIcc (0 : ℝ) (8 * s / 3),
      ((1 - bZ (x : ℂ) : ℝ) : ℂ) * conj κ * η.h x = 0 := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    rw [bZ_one (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]; linarith [hx.2])]
    simp
  have j1 : IntervalIntegrable (fun x : ℝ => ((1 - bZ (x : ℂ) : ℝ) : ℂ) * conj κ * η.h x) volume
      0 (8 * s / 3) :=
    (intervalIntegrable_const (c := (0 : ℂ))).congr (fun x hx => by
      rw [uIoc_of_le (by linarith)] at hx
      exact (zero_part x (by rw [uIcc_of_le (by linarith)]; exact Ioc_subset_Icc_self hx)).symm)
  have hbc : Continuous (fun x : ℝ => ((1 - bZ (x : ℂ) : ℝ) : ℂ)) :=
    continuous_ofReal.comp (continuous_const.sub (bZ.continuous.comp continuous_ofReal))
  have j2 : IntervalIntegrable (fun x : ℝ => ((1 - bZ (x : ℂ) : ℝ) : ℂ) * conj κ * η.h x) volume
      (8 * s / 3) (3 / 8) :=
    ((hbc.continuousOn.mul continuousOn_const).mul
      (by rw [uIcc_of_le (by linarith)]; exact hhc)).intervalIntegrable
  rw [z1, zero_add, e2, ← integral_add_adjacent_intervals j1 j2, integral_congr zero_part]
  simp only [intervalIntegral.integral_zero, zero_add]
  rw [← intervalIntegral.integral_const_mul]
  refine integral_congr fun x _ => ?_
  ring

include hs hs16 in
/-- The line term of the inner parts (substitution `y = s/x`). -/
theorem line_inner {Φu Φl : ℂ → ℂ}
    (hΦ : ∀ x : ℝ, x ∈ Icc (-3 / 8 : ℝ) (3 / 8) → Φu x - Φl x = if 0 < x then
      -(((bZ ((s : ℂ) / x) : ℝ) : ℂ) * conj κ * η.h ((s : ℂ) / x) * (-((s : ℂ) / (x : ℂ) ^ 2)))
      else 0)
    (hc : ContinuousOn (fun x : ℝ => Φu x - Φl x) (Icc (-3 / 8) (3 / 8)))
    (hhc : ContinuousOn (fun x : ℝ => η.h x) (Icc (8 * s / 3) (1 / 3))) :
    (∫ x : ℝ in (-3 / 8 : ℝ)..(3 / 8), (Φu x - Φl x)) =
      conj κ * ∫ x : ℝ in (8 * s / 3)..(3 / 8), ((bZ (x : ℂ) : ℝ) : ℂ) * η.h x := by
  have i1 : IntervalIntegrable (fun x : ℝ => Φu x - Φl x) volume (-3 / 8) 0 :=
    (hc.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable
  have i2 : IntervalIntegrable (fun x : ℝ => Φu x - Φl x) volume 0 (3 / 8) :=
    (hc.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable
  rw [← integral_add_adjacent_intervals i1 i2]
  have z1 : (∫ x : ℝ in (-3 / 8 : ℝ)..0, (Φu x - Φl x)) = 0 := by
    rw [integral_congr (g := fun _ => (0 : ℂ)) (fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx
      rw [hΦ x ⟨hx.1, by linarith [hx.2]⟩, if_neg (not_lt.mpr hx.2)])]
    simp
  set G : ℝ → ℂ := fun x =>
    -(((bZ ((s : ℂ) / x) : ℝ) : ℂ) * conj κ * η.h ((s : ℂ) / x) * (-((s : ℂ) / (x : ℂ) ^ 2)))
  have e2 : (∫ x : ℝ in (0 : ℝ)..(3 / 8), (Φu x - Φl x)) = ∫ x : ℝ in (0 : ℝ)..(3 / 8), G x := by
    refine integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le (by norm_num)] at hx
    rw [hΦ x ⟨by linarith [hx.1], hx.2⟩, if_pos hx.1]
  have zero_part : ∀ x ∈ uIcc (0 : ℝ) (3 * s), G x = 0 := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    rcases hx.1.lt_or_eq with h0 | h0
    · have : 1 / 3 ≤ ‖(s : ℂ) / x‖ := by
        rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hs, abs_of_pos h0, le_div_iff₀ h0]
        linarith [hx.2]
      simp only [G, bZ_zero this]; simp
    · simp [G, ← h0]
  have j1 : IntervalIntegrable G volume 0 (3 * s) :=
    (intervalIntegrable_const (c := (0 : ℂ))).congr (fun x hx => by
      rw [uIoc_of_le (by linarith)] at hx
      exact (zero_part x (by rw [uIcc_of_le (by linarith)]; exact Ioc_subset_Icc_self hx)).symm)
  set g : ℝ → ℂ := fun y => ((bZ (y : ℂ) : ℝ) : ℂ) * η.h y
  have hgc : ContinuousOn g (Icc (8 * s / 3) (1 / 3)) :=
    (continuous_ofReal.comp (bZ.continuous.comp continuous_ofReal)).continuousOn.mul hhc
  have hG : ∀ x ∈ uIcc (3 * s) (3 / 8), G x = -conj κ * ((-(s / x ^ 2) : ℝ) • g (s / x)) := by
    intro x hx
    simp only [G, g, Complex.real_smul]
    push_cast
    ring
  have hf : ∀ x ∈ uIcc (3 * s) (3 / 8), HasDerivAt (fun x : ℝ => s / x) (-(s / x ^ 2)) x := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have := (hasDerivAt_inv hx0).const_mul s
    convert this using 1
    field_simp
  have hf' : ContinuousOn (fun x : ℝ => -(s / x ^ 2)) (uIcc (3 * s) (3 / 8)) := by
    apply ContinuousOn.neg
    apply continuousOn_const.div (continuousOn_pow 2)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact pow_ne_zero 2 (by linarith [hx.1])
  have himg : (fun x : ℝ => s / x) '' uIcc (3 * s) (3 / 8) ⊆ Icc (8 * s / 3) (1 / 3) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [uIcc_of_le (by linarith)] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    constructor
    · rw [le_div_iff₀ hx0]; nlinarith [hx.2]
    · rw [div_le_iff₀ hx0]; linarith [hx.1]
  have hsub := integral_comp_smul_deriv' hf hf' (hgc.mono himg)
  have e3 : (∫ x : ℝ in (3 * s)..(3 / 8), G x) = -conj κ * ∫ y : ℝ in (1 / 3 : ℝ)..(8 * s / 3), g y := by
    rw [integral_congr hG, intervalIntegral.integral_const_mul]
    congr 1
    rw [show (fun x : ℝ => (-(s / x ^ 2)) • g (s / x)) = fun x => (-(s / x ^ 2)) • (g ∘ fun x => s / x) x
      from rfl, hsub]
    congr 1 <;> field_simp
  have j2 : IntervalIntegrable G volume (3 * s) (3 / 8) := by
    have hcont : ContinuousOn (fun x : ℝ => -conj κ * ((-(s / x ^ 2) : ℝ) • g (s / x)))
        (uIcc (3 * s) (3 / 8)) :=
      continuousOn_const.mul ((continuous_ofReal.comp_continuousOn hf').mul
        (hgc.comp (fun x hx => (hf x hx).continuousAt.continuousWithinAt) (fun x hx => himg ⟨x, hx, rfl⟩))
        |>.congr fun x _ => by simp [Complex.real_smul])
    exact (hcont.congr fun x hx => hG x hx).intervalIntegrable
  rw [z1, zero_add, e2, ← integral_add_adjacent_intervals j1 j2, integral_congr zero_part, e3]
  simp only [intervalIntegral.integral_zero, zero_add]
  rw [integral_symm]
  have hz2 : ∀ y ∈ uIcc (1 / 3 : ℝ) (3 / 8), g y = 0 := by
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    simp only [g]
    rw [bZ_zero (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hy.1])]; exact hy.1)]
    simp
  have k1 : IntervalIntegrable g volume (8 * s / 3) (1 / 3) :=
    (hgc.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
  have k2 : IntervalIntegrable g volume (1 / 3) (3 / 8) :=
    (intervalIntegrable_const (c := (0 : ℂ))).congr (fun y hy => by
      rw [uIoc_of_le (by norm_num)] at hy
      exact (hz2 y (by rw [uIcc_of_le (by norm_num)]; exact Ioc_subset_Icc_self hy)).symm)
  rw [← integral_add_adjacent_intervals k1 k2, integral_congr hz2]
  simp

end NeckSlit

section NeckHalves

variable {s : ℝ} (hs : 0 < s) (hs16 : s < 1 / 16) (ω η : PlanarForm (s : ℂ))

theorem norm_ofReal_s (hs : 0 < s) : ‖(s : ℂ)‖ = s := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]

include hs hs16 in
/-- Green for an outer half: the area lives on the neck region. -/
theorem outer_half {D : Set ℂ} (hD : IsOpen D) (hDN : D ⊆ NA (s : ℂ)) {H : ℂ → ℂ}
    (hH : ∀ z ∈ D, HasDerivAt H (ω.h z) z) {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hQ : Icc x₀ x₁ ×ℂ Icc y₀ y₁ ⊆ D ∪ ball 0 (1 / 5)) (hQc : Icc x₀ x₁ ×ℂ Icc y₀ y₁ ⊆ cSqZ) :
    rectBdry (outerD D (fun z => conj (H z) * η.h z)) x₀ x₁ y₀ y₁ =
      ∫ z in NR (s : ℂ) ∩ (Icc x₀ x₁ ×ℂ Icc y₀ y₁),
        lam (fderiv ℝ (outerD D (fun z => conj (H z) * η.h z)) z) := by
  have hHd : DifferentiableOn ℂ H D := fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  have hΨ := contDiffOn_conj_mul hD hHd (η.hh.mono hDN)
  rw [rectBdry_eq_area (hD.union isOpen_ball) (contDiffOn_outerD hD hΨ) hx hy hQ]
  apply setIntegral_eq_of_subset_of_forall_diff_eq_zero (measurableSet_rect _ _ _ _)
    inter_subset_right
  intro z hz
  have hn := norm_lt_fifth_of_cSqZ_not_NR (τ := (s : ℂ)) (by rw [norm_ofReal_s hs]; exact hs16)
    (hQc hz.1) (fun h => hz.2 ⟨h, hz.1⟩)
  have he : outerD D (fun z => conj (H z) * η.h z) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0 : ℂ) (1 / 5) by simpa using hn)]
      with z' hz'
    exact outerD_eq_zero (by simpa using hz')
  rw [he.fderiv_eq, fderiv_const_apply]
  simp [lam]

include hs hs16 in
/-- Green for an inner half: the area lives on the inverted neck region. -/
theorem inner_half {D : Set ℂ} (hD : IsOpen D) (hDN : D ⊆ NA (s : ℂ)) {H : ℂ → ℂ}
    (hH : ∀ z ∈ D, HasDerivAt H (ω.h z) z) {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hQ : Icc x₀ x₁ ×ℂ Icc y₀ y₁ ⊆ ND (s : ℂ) D ∪ ball 0 (3 * ‖(s : ℂ)‖))
    (hQc : Icc x₀ x₁ ×ℂ Icc y₀ y₁ ⊆ cSqZ) :
    rectBdry (innerD (s : ℂ) D (fun z => conj (H z) * η.h z)) x₀ x₁ y₀ y₁ =
      ∫ u in NRu (s : ℂ) ∩ (Icc x₀ x₁ ×ℂ Icc y₀ y₁),
        lam (fderiv ℝ (innerD (s : ℂ) D (fun z => conj (H z) * η.h z)) u) := by
  have hHd : DifferentiableOn ℂ H D := fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  have hΨ := contDiffOn_conj_mul hD hHd (η.hh.mono hDN)
  rw [rectBdry_eq_area ((isOpen_ND _ hD).union isOpen_ball) (contDiffOn_innerD hD hΨ) hx hy hQ]
  apply setIntegral_eq_of_subset_of_forall_diff_eq_zero (measurableSet_rect _ _ _ _)
    inter_subset_right
  intro u hu
  have hn := norm_lt_three_of_cSqZ_not_NRu (τ := (s : ℂ)) (by exact_mod_cast hs.ne')
    (by rw [norm_ofReal_s hs]; exact hs16) (hQc hu.1) (fun h => hu.2 ⟨h, hu.1⟩)
  have he : innerD (s : ℂ) D (fun z => conj (H z) * η.h z) =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds (show u ∈ ball (0 : ℂ) (3 * ‖(s : ℂ)‖) by simpa using hn)]
      with u' hu'
    exact innerD_eq_zero (by simpa using hu')
  rw [he.fderiv_eq, fderiv_const_apply]
  simp [lam]

include hs in
/-- The substitution `z = τ/u` on a half. -/
theorem half_cov {D : Set ℂ} (hD : IsOpen D) (hDN : D ⊆ NA (s : ℂ)) {H : ℂ → ℂ}
    (hH : ∀ z ∈ D, HasDerivAt H (ω.h z) z) {Q Q' : Set ℂ} (hQm : MeasurableSet Q)
    (himg : (fun u => (s : ℂ) / u) '' (NRu (s : ℂ) ∩ Q) = NR (s : ℂ) ∩ Q')
    (hmem : ∀ u ∈ NRu (s : ℂ) ∩ Q, (s : ℂ) / u ∈ D) :
    (∫ z in NR (s : ℂ) ∩ Q', lam (fderiv ℝ (bPart (fun z => conj (H z) * η.h z)) z)) =
      ∫ u in NRu (s : ℂ) ∩ Q, lam (fderiv ℝ (innerD (s : ℂ) D (fun z => conj (H z) * η.h z)) u) := by
  have hτ0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  set Ψ : ℂ → ℂ := fun z => conj (H z) * η.h z
  have hHd : DifferentiableOn ℂ H D := fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  have hΨ : ContDiffOn ℝ 1 Ψ D := contDiffOn_conj_mul hD hHd (η.hh.mono hDN)
  have hbP : ContDiffOn ℝ 1 (bPart Ψ) D :=
    (ofRealCLM.contDiff.comp bZ.contDiff).contDiffOn.mul hΨ
  have hm : MeasurableSet (NRu (s : ℂ) ∩ Q) := (measurableSet_NRu _).inter hQm
  have hinj : InjOn (fun u => (s : ℂ) / u) (NRu (s : ℂ) ∩ Q) := by
    intro u _ v _ h
    have := congrArg (fun w => (s : ℂ) / w) h
    simp only [div_div_cancel₀ hτ0] at this
    exact this
  have hder : ∀ u ∈ NRu (s : ℂ) ∩ Q, HasFDerivWithinAt (fun u => (s : ℂ) / u)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-((s : ℂ) / u ^ 2))).restrictScalars ℝ)
        (NRu (s : ℂ) ∩ Q) u :=
    fun u hu => ((hasDerivAt_inv_tau _ hu.1.1).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume hm hder hinj]
  refine setIntegral_congr_fun hm fun u hu => ?_
  have hN : u ∈ ND (s : ℂ) D := ⟨hu.1.1, hmem u hu⟩
  have he : innerD (s : ℂ) D Ψ =ᶠ[𝓝 u] fun v => bPart Ψ ((s : ℂ) / v) * (-((s : ℂ) / v ^ 2)) := by
    filter_upwards [(isOpen_ND _ hD).mem_nhds hN] with v hv
    rw [innerD, if_pos hv, bPart]
  have hdiff : DifferentiableAt ℝ (bPart Ψ) ((s : ℂ) / u) :=
    (hbP.differentiableOn one_ne_zero _ (hmem u hu)).differentiableAt (hD.mem_nhds (hmem u hu))
  rw [he.fderiv_eq, lam_comp_mul hdiff.hasFDerivAt (hasDerivAt_inv_tau _ hu.1.1)
    (hasDerivAt_neg_tau_sq _ hu.1.1), ArithCoh.Theta.det_restrictScalars_toSpanSingleton,
    abs_of_nonneg (Complex.normSq_nonneg _), Complex.real_smul, Complex.normSq_eq_conj_mul_self]
  ring

/-- The pointwise recombination of the two parts. -/
theorem half_point {D : Set ℂ} (hD : IsOpen D) (hDN : D ⊆ NA (s : ℂ)) {H : ℂ → ℂ}
    (hH : ∀ z ∈ D, HasDerivAt H (ω.h z) z) {z : ℂ} (hz : z ∈ D) :
    lam (fderiv ℝ (outerD D (fun z => conj (H z) * η.h z)) z) +
        lam (fderiv ℝ (bPart (fun z => conj (H z) * η.h z)) z) =
      2 * I * (conj (ω.h z) * η.h z) := by
  set Ψ : ℂ → ℂ := fun z => conj (H z) * η.h z with hΨdef
  have hHd : DifferentiableOn ℂ H D := fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  have hΨ : ContDiffOn ℝ 1 Ψ D := contDiffOn_conj_mul hD hHd (η.hh.mono hDN)
  have hbP : ContDiffOn ℝ 1 (bPart Ψ) D :=
    (ofRealCLM.contDiff.comp bZ.contDiff).contDiffOn.mul hΨ
  have hnA : D ∈ 𝓝 z := hD.mem_nhds hz
  have he : outerD D Ψ =ᶠ[𝓝 z] fun z => ((1 - bZ z : ℝ) : ℂ) * Ψ z := by
    filter_upwards [hnA] with z' hz'
    rw [outerD, if_pos hz']
  have hd1 : DifferentiableAt ℝ (fun z => ((1 - bZ z : ℝ) : ℂ) * Ψ z) z :=
    ((ofRealCLM.contDiff.comp (contDiff_const.sub bZ.contDiff)).contDiffAt.mul
      ((hΨ z hz).contDiffAt hnA)).differentiableAt one_ne_zero
  have hd2 : DifferentiableAt ℝ (bPart Ψ) z := (hbP.differentiableOn one_ne_zero _ hz).differentiableAt hnA
  have hsum : (fun z => ((1 - bZ z : ℝ) : ℂ) * Ψ z) + bPart Ψ = Ψ := by
    funext w; simp only [Pi.add_apply, bPart]; push_cast; ring
  rw [he.fderiv_eq, ← lam_add, ← fderiv_add hd1 hd2, hsum]
  have hG : HasDerivAt η.h (deriv η.h z) z :=
    ((η.hh z (hDN hz)).differentiableAt ((isOpen_annulus 0 _ 1).mem_nhds (hDN hz))).hasDerivAt
  rw [hΨdef, lam_conj_mul (hH z hz) hG]
  ring

end NeckHalves

section NeckMain

variable {s : ℝ} (hs : 0 < s) (hs16 : s < 1 / 16) (ω η : PlanarForm (s : ℂ)) {Hu Hl : ℂ → ℂ}
  {κ : ℂ} (hHu : ∀ z ∈ HU (s : ℂ), HasDerivAt Hu (ω.h z) z)
  (hHl : ∀ z ∈ HL (s : ℂ), HasDerivAt Hl (ω.h z) z)
  (hneg : ∀ z ∈ NA (s : ℂ), z.im = 0 → z.re < 0 → Hu z = Hl z)
  (hpos : ∀ z ∈ NA (s : ℂ), z.im = 0 → 0 < z.re → Hu z = Hl z + κ)

theorem ne_zero_of_NA {τ z : ℂ} (h : z ∈ NA τ) : z ≠ 0 := by
  intro h0; have := h.1; rw [h0] at this; simp at this; linarith [norm_nonneg τ]

theorem mem_HL_of {τ z : ℂ} (hA : z ∈ NA τ) (him : z.im ≤ 0) : z ∈ HL τ := by
  refine ⟨hA, ?_⟩
  by_cases hr : z.re = 0
  · right; exact lt_of_le_of_ne him (fun h => ne_zero_of_NA hA (Complex.ext hr h))
  · exact Or.inl hr

theorem mem_HU_of {τ z : ℂ} (hA : z ∈ NA τ) (him : 0 ≤ z.im) : z ∈ HU τ := by
  refine ⟨hA, ?_⟩
  by_cases hr : z.re = 0
  · right; exact lt_of_le_of_ne him (fun h => ne_zero_of_NA hA (Complex.ext hr h.symm))
  · exact Or.inl hr

theorem mem_zLo_of {z : ℂ} (h : z ∈ cSqZ) (him : z.im ≤ 0) : z ∈ zLo := by
  rw [mem_reProdIm] at h ⊢; exact ⟨h.1, h.2.1, him⟩

theorem mem_zUp_of {z : ℂ} (h : z ∈ cSqZ) (him : 0 ≤ z.im) : z ∈ zUp := by
  rw [mem_reProdIm] at h ⊢; exact ⟨h.1, him, h.2.2⟩

theorem im_zLo {z : ℂ} (h : z ∈ zLo) : z.im ≤ 0 := by rw [mem_reProdIm] at h; exact h.2.2
theorem im_zUp {z : ℂ} (h : z ∈ zUp) : 0 ≤ z.im := by rw [mem_reProdIm] at h; exact h.2.1

include hs in
theorem im_div_nonpos {u : ℂ} (h : 0 ≤ u.im) : ((s : ℂ) / u).im ≤ 0 := by
  rw [div_real_im]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (normSq_nonneg _)

include hs in
theorem im_div_nonneg {u : ℂ} (h : u.im ≤ 0) : 0 ≤ ((s : ℂ) / u).im := by
  rw [div_real_im]
  exact div_nonneg (by nlinarith) (normSq_nonneg _)

include hs in
theorem image_half (hd : ∀ u : ℂ, 0 ≤ u.im → ((s : ℂ) / u).im ≤ 0)
    (hd' : ∀ z : ℂ, z.im ≤ 0 → 0 ≤ ((s : ℂ) / z).im) :
    (fun u => (s : ℂ) / u) '' (NRu (s : ℂ) ∩ zUp) = NR (s : ℂ) ∩ zLo := by
  have hτ0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  ext z
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    exact ⟨hu1.2, mem_zLo_of hu1.2.2.1 (hd u (im_zUp hu2))⟩
  · rintro ⟨hz1, hz2⟩
    have hz0 := ne_zero_of_NA hz1.1
    refine ⟨(s : ℂ) / z, ⟨⟨div_ne_zero hτ0 hz0, by rw [div_div_cancel₀ hτ0]; exact hz1⟩,
      mem_zUp_of hz1.2.2 (hd' z (im_zLo hz2))⟩, div_div_cancel₀ hτ0⟩

include hs in
theorem image_half' (hd : ∀ u : ℂ, u.im ≤ 0 → 0 ≤ ((s : ℂ) / u).im)
    (hd' : ∀ z : ℂ, 0 ≤ z.im → ((s : ℂ) / z).im ≤ 0) :
    (fun u => (s : ℂ) / u) '' (NRu (s : ℂ) ∩ zLo) = NR (s : ℂ) ∩ zUp := by
  have hτ0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  ext z
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    exact ⟨hu1.2, mem_zUp_of hu1.2.2.1 (hd u (im_zLo hu2))⟩
  · rintro ⟨hz1, hz2⟩
    have hz0 := ne_zero_of_NA hz1.1
    refine ⟨(s : ℂ) / z, ⟨⟨div_ne_zero hτ0 hz0, by rw [div_div_cancel₀ hτ0]; exact hz1⟩,
      mem_zLo_of hz1.2.2 (hd' z (im_zUp hz2))⟩, div_div_cancel₀ hτ0⟩

include hs hs16 hHu hHl hneg hpos in
/-- **Green's theorem on the neck region, cut along the real axis.** -/
theorem neck_green_slit :
    rectBdry (pw 0 (fun z => conj (Hl z) * η.h z) (fun z => conj (Hu z) * η.h z))
        (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) +
      rectBdry (pw 0 (fun u => conj (Hu ((s : ℂ) / u)) * η.h ((s : ℂ) / u) * (-((s : ℂ) / u ^ 2)))
        (fun u => conj (Hl ((s : ℂ) / u)) * η.h ((s : ℂ) / u) * (-((s : ℂ) / u ^ 2))))
        (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) +
      conj κ * (∫ x : ℝ in (8 * s / 3)..(3 / 8), η.h x) =
      2 * I * ∫ z in NR (s : ℂ), conj (ω.h z) * η.h z := by
  have hτ0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsn := norm_ofReal_s hs
  set ΨL : ℂ → ℂ := fun z => conj (Hl z) * η.h z with hΨL
  set ΨU : ℂ → ℂ := fun z => conj (Hu z) * η.h z with hΨU
  have hLN : HL (s : ℂ) ⊆ NA (s : ℂ) := fun z hz => hz.1
  have hUN : HU (s : ℂ) ⊆ NA (s : ℂ) := fun z hz => hz.1
  have oL := isOpen_HL (s : ℂ)
  have oU := isOpen_HU (s : ℂ)
  have dL : DifferentiableOn ℂ Hl (HL (s : ℂ)) := fun z hz =>
    (hHl z hz).differentiableAt.differentiableWithinAt
  have dU : DifferentiableOn ℂ Hu (HU (s : ℂ)) := fun z hz =>
    (hHu z hz).differentiableAt.differentiableWithinAt
  have cΨL : ContDiffOn ℝ 1 ΨL (HL (s : ℂ)) := contDiffOn_conj_mul oL dL (η.hh.mono hLN)
  have cΨU : ContDiffOn ℝ 1 ΨU (HU (s : ℂ)) := contDiffOn_conj_mul oU dU (η.hh.mono hUN)
  -- Green on the four halves
  have oz1 := outer_half hs hs16 ω η oL hLN hHl (x₀ := -3 / 8) (x₁ := 3 / 8) (y₀ := -3 / 8) (y₁ := 0)
    (by norm_num) (by norm_num) (zLo_subset hs hs16) zLo_subset_cSqZ
  have oz2 := outer_half hs hs16 ω η oU hUN hHu (x₀ := -3 / 8) (x₁ := 3 / 8) (y₀ := 0) (y₁ := 3 / 8)
    (by norm_num) (by norm_num) (zUp_subset hs hs16) zUp_subset_cSqZ
  have in1 := inner_half hs hs16 ω η oU hUN hHu (x₀ := -3 / 8) (x₁ := 3 / 8) (y₀ := -3 / 8) (y₁ := 0)
    (by norm_num) (by norm_num) (uLo_subset hs hs16) zLo_subset_cSqZ
  have in2 := inner_half hs hs16 ω η oL hLN hHl (x₀ := -3 / 8) (x₁ := 3 / 8) (y₀ := 0) (y₁ := 3 / 8)
    (by norm_num) (by norm_num) (uUp_subset hs hs16) zUp_subset_cSqZ
  have cov1 := half_cov hs ω η oL hLN hHl (Q := zUp) (Q' := zLo) (measurableSet_rect _ _ _ _)
    (image_half hs (fun u h => im_div_nonpos hs h) (fun z h => im_div_nonneg hs h))
    (fun u hu => mem_HL_of hu.1.2.1 (im_div_nonpos hs (im_zUp hu.2)))
  have cov2 := half_cov hs ω η oU hUN hHu (Q := zLo) (Q' := zUp) (measurableSet_rect _ _ _ _)
    (image_half' hs (fun u h => im_div_nonneg hs h) (fun z h => im_div_nonpos hs h))
    (fun u hu => mem_HU_of hu.1.2.1 (im_div_nonneg hs (im_zLo hu.2)))
  -- splitting along the real axis
  have k1 : ContinuousOn (outerD (HL (s : ℂ)) ΨL) zLo :=
    (contDiffOn_outerD oL cΨL).continuousOn.mono (zLo_subset hs hs16)
  have k2 : ContinuousOn (outerD (HU (s : ℂ)) ΨU) zUp :=
    (contDiffOn_outerD oU cΨU).continuousOn.mono (zUp_subset hs hs16)
  have k3 : ContinuousOn (innerD (s : ℂ) (HU (s : ℂ)) ΨU) zLo :=
    (contDiffOn_innerD oU cΨU).continuousOn.mono (uLo_subset hs hs16)
  have k4 : ContinuousOn (innerD (s : ℂ) (HL (s : ℂ)) ΨL) zUp :=
    (contDiffOn_innerD oL cΨL).continuousOn.mono (uUp_subset hs hs16)
  have spz := rectBdry_split_mid (x₀ := -3 / 8) (x₁ := 3 / 8) (y₀ := -3 / 8) (c := 0) (y₁ := 3 / 8)
    (by norm_num) (by norm_num) (by norm_num) k1 k2
  have spu := rectBdry_split_mid (x₀ := -3 / 8) (x₁ := 3 / 8) (y₀ := -3 / 8) (c := 0) (y₁ := 3 / 8)
    (by norm_num) (by norm_num) (by norm_num) k3 k4
  simp only [ofReal_zero, zero_mul, add_zero] at spz spu
  -- boundary values
  have bz : rectBdry (pw 0 (outerD (HL (s : ℂ)) ΨL) (outerD (HU (s : ℂ)) ΨU))
      (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) = rectBdry (pw 0 ΨL ΨU) (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) := by
    apply rectBdry_congr bdryIn_edgeZ
    intro z hz
    have hA : z ∈ NA (s : ℂ) := ⟨by rw [sub_zero, hsn]; linarith [hz.1], by rw [sub_zero]; linarith [hz.2]⟩
    have hb : bZ z = 0 := bZ_zero (by linarith [hz.1])
    unfold pw
    split_ifs with h
    · rw [outerD, if_pos (mem_HL_of hA h), hb]; simp
    · rw [outerD, if_pos (mem_HU_of hA (by push_neg at h; exact h.le)), hb]; simp
  have bu : rectBdry (pw 0 (innerD (s : ℂ) (HU (s : ℂ)) ΨU) (innerD (s : ℂ) (HL (s : ℂ)) ΨL))
      (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) =
      rectBdry (pw 0 (fun u => conj (Hu ((s : ℂ) / u)) * η.h ((s : ℂ) / u) * (-((s : ℂ) / u ^ 2)))
        (fun u => conj (Hl ((s : ℂ) / u)) * η.h ((s : ℂ) / u) * (-((s : ℂ) / u ^ 2))))
        (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) := by
    apply rectBdry_congr bdryIn_edgeZ
    intro u hu
    have hup : 0 < ‖u‖ := by linarith [hu.1]
    have h0 : u ≠ 0 := norm_pos_iff.mp hup
    have hsm : ‖(s : ℂ) / u‖ ≤ 1 / 6 := by
      rw [norm_div, hsn, div_le_iff₀ hup]; nlinarith [hu.1]
    have hA : (s : ℂ) / u ∈ NA (s : ℂ) := by
      refine ⟨?_, ?_⟩ <;> simp only [sub_zero]
      · rw [norm_div, hsn, lt_div_iff₀ hup]; nlinarith [hu.2]
      · linarith
    have hb : bZ ((s : ℂ) / u) = 1 := bZ_one (by linarith)
    unfold pw
    split_ifs with h
    · rw [innerD, if_pos ⟨h0, mem_HU_of hA (im_div_nonneg hs h)⟩, hb]; simp [hΨU]
    · rw [innerD, if_pos ⟨h0, mem_HL_of hA (im_div_nonpos hs (by push_neg at h; exact h.le))⟩, hb]
      simp [hΨL]
  rw [bz] at spz
  rw [bu] at spu
  -- the line terms
  have hcl : ContinuousOn (fun x : ℝ => η.h x) (Icc (8 * s / 3) (3 / 8)) := by
    refine η.hh.continuousOn.comp continuous_ofReal.continuousOn fun x hx => ?_
    refine ⟨?_, ?_⟩ <;> simp only [sub_zero, Complex.norm_real, Real.norm_eq_abs, hsn]
    · rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
    · rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2]
  have realMem : ∀ x : ℝ, x ∈ Icc (-3 / 8 : ℝ) (3 / 8) → (x : ℂ) ∈ zLo ∧ (x : ℂ) ∈ zUp := fun x hx =>
    ⟨by rw [mem_reProdIm]; exact ⟨by simpa using hx, by simp; norm_num⟩,
      by rw [mem_reProdIm]; exact ⟨by simpa using hx, by simp; norm_num⟩⟩
  have L1 := line_outer hs hs16 η (κ := κ) (Φu := outerD (HU (s : ℂ)) ΨU)
    (Φl := outerD (HL (s : ℂ)) ΨL) (fun x hx => by
      by_cases hn : ‖(x : ℂ)‖ < 1 / 5
      · rw [outerD_eq_zero hn, outerD_eq_zero hn, sub_zero]
        split_ifs with hx0
        · rw [bZ_one hn.le]; simp
        · rfl
      · push_neg at hn
        have hA := mem_NA_of_cSqZ hs hs16 (zLo_subset_cSqZ (realMem x hx).1) hn
        have hr : (x : ℂ).re ≠ 0 := by
          intro h; simp at h; rw [h] at hn; simp at hn; linarith
        rw [outerD, outerD, if_pos ⟨hA, Or.inl hr⟩, if_pos ⟨hA, Or.inl hr⟩]
        simp only [hΨL, hΨU]
        split_ifs with hx0
        · rw [hpos _ hA (by simp) (by simpa using hx0), map_add]; ring
        · have hx1 : x ≠ 0 := fun h => hr (by rw [h]; simp)
          have hxn : x < 0 := lt_of_le_of_ne (not_lt.mp hx0) hx1
          rw [hneg _ hA (by simp) (by simpa using hxn)]; ring)
    ((k2.comp continuous_ofReal.continuousOn (fun x hx => (realMem x hx).2)).sub
      (k1.comp continuous_ofReal.continuousOn (fun x hx => (realMem x hx).1))) hcl
  have divR : ∀ x : ℝ, (s : ℂ) / (x : ℂ) = ((s / x : ℝ) : ℂ) := fun x => by push_cast; ring
  have hcl' : ContinuousOn (fun x : ℝ => η.h x) (Icc (8 * s / 3) (1 / 3)) :=
    hcl.mono (Icc_subset_Icc le_rfl (by norm_num))
  have L2 := line_inner hs hs16 η (κ := κ) (Φu := innerD (s : ℂ) (HL (s : ℂ)) ΨL)
    (Φl := innerD (s : ℂ) (HU (s : ℂ)) ΨU) (fun x hx => by
      by_cases hn : ‖(x : ℂ)‖ < 3 * ‖(s : ℂ)‖
      · rw [innerD_eq_zero hn, innerD_eq_zero hn, sub_zero]
        split_ifs with hx0
        · have hx0' : (0 : ℝ) < x := hx0
          have : 1 / 3 ≤ ‖(s : ℂ) / x‖ := by
            rw [norm_div, hsn, le_div_iff₀ (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0']; exact hx0')]
            rw [hsn] at hn; linarith
          rw [bZ_zero this]; simp
        · rfl
      · push_neg at hn
        rw [hsn] at hn
        have hx0 : (x : ℂ) ≠ 0 := by intro h; rw [h, norm_zero] at hn; linarith
        have hA := inv_mem_NA_of hs hs16 (zLo_subset_cSqZ (realMem x hx).1) hn
        have hx0r : x ≠ 0 := by exact_mod_cast hx0
        have hre : ((s : ℂ) / x).re = s / x := by rw [divR]; simp
        have him : ((s : ℂ) / x).im = 0 := by rw [divR]; simp
        have hre0 : ((s : ℂ) / x).re ≠ 0 := by rw [hre]; exact div_ne_zero hs.ne' hx0r
        rw [innerD, innerD, if_pos ⟨hx0, hA, Or.inl hre0⟩, if_pos ⟨hx0, hA, Or.inl hre0⟩]
        simp only [hΨL, hΨU]
        split_ifs with hxp
        · rw [hpos _ hA him (by rw [hre]; exact div_pos hs hxp), map_add]; ring
        · have hxn : x < 0 := lt_of_le_of_ne (not_lt.mp hxp) hx0r
          rw [hneg _ hA him (by rw [hre]; exact div_neg_of_pos_of_neg hs hxn)]; ring)
    ((k4.comp continuous_ofReal.continuousOn (fun x hx => (realMem x hx).2)).sub
      (k3.comp continuous_ofReal.continuousOn (fun x hx => (realMem x hx).1))) hcl'
  -- the areas
  have mL : MeasurableSet (NR (s : ℂ) ∩ zLo) := (measurableSet_NR _).inter (measurableSet_rect _ _ _ _)
  have mU : MeasurableSet (NR (s : ℂ) ∩ zUp) := (measurableSet_NR _).inter (measurableSet_rect _ _ _ _)
  set K : Set ℂ := {z : ℂ | ‖z‖ ≤ 3 / 4 ∧ 4 / 3 * s ≤ ‖z‖}
  have hK : IsCompact K := by
    have : K = closedBall 0 (3 / 4) ∩ {z | 4 / 3 * s ≤ ‖z‖} := by
      ext z; simp [K, mem_closedBall, dist_zero_right]
    rw [this]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hKN : K ⊆ NA (s : ℂ) := fun z hz =>
    ⟨by rw [sub_zero, hsn]; linarith [hz.2], by rw [sub_zero]; linarith [hz.1]⟩
  have hNRK : NR (s : ℂ) ⊆ K := by
    intro z hz
    refine ⟨norm_le_of_cSqZ hz.2.1, ?_⟩
    have hzp : 0 < ‖z‖ := norm_pos_iff.mpr (ne_zero_of_NA hz.1)
    have := norm_le_of_cSqZ hz.2.2
    rw [norm_div, hsn, div_le_iff₀ hzp] at this
    linarith
  have hKL : K ∩ zLo ⊆ HL (s : ℂ) := fun z hz => mem_HL_of (hKN hz.1) (im_zLo hz.2)
  have hKU : K ∩ zUp ⊆ HU (s : ℂ) := fun z hz => mem_HU_of (hKN hz.1) (im_zUp hz.2)
  have hbL : ContDiffOn ℝ 1 (bPart ΨL) (HL (s : ℂ)) :=
    (ofRealCLM.contDiff.comp bZ.contDiff).contDiffOn.mul cΨL
  have hbU : ContDiffOn ℝ 1 (bPart ΨU) (HU (s : ℂ)) :=
    (ofRealCLM.contDiff.comp bZ.contDiff).contDiffOn.mul cΨU
  have sumL : (∫ z in NR (s : ℂ) ∩ zLo, lam (fderiv ℝ (outerD (HL (s : ℂ)) ΨL) z)) +
      (∫ z in NR (s : ℂ) ∩ zLo, lam (fderiv ℝ (bPart ΨL) z)) =
      2 * I * ∫ z in NR (s : ℂ) ∩ zLo, conj (ω.h z) * η.h z := by
    rw [← MeasureTheory.integral_add ((integrableOn_lam (oL.union isOpen_ball) (contDiffOn_outerD oL cΨL)
        (isCompact_rect _ _ _ _) (zLo_subset hs hs16)).mono_set inter_subset_right)
      ((integrableOn_lam oL hbL (hK.inter_right (isCompact_rect _ _ _ _).isClosed) hKL).mono_set
        fun z hz => ⟨hNRK hz.1, hz.2⟩), ← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun mL fun z hz =>
      half_point ω η oL hLN hHl (mem_HL_of hz.1.1 (im_zLo hz.2))
  have sumU : (∫ z in NR (s : ℂ) ∩ zUp, lam (fderiv ℝ (outerD (HU (s : ℂ)) ΨU) z)) +
      (∫ z in NR (s : ℂ) ∩ zUp, lam (fderiv ℝ (bPart ΨU) z)) =
      2 * I * ∫ z in NR (s : ℂ) ∩ zUp, conj (ω.h z) * η.h z := by
    rw [← MeasureTheory.integral_add ((integrableOn_lam (oU.union isOpen_ball) (contDiffOn_outerD oU cΨU)
        (isCompact_rect _ _ _ _) (zUp_subset hs hs16)).mono_set inter_subset_right)
      ((integrableOn_lam oU hbU (hK.inter_right (isCompact_rect _ _ _ _).isClosed) hKU).mono_set
        fun z hz => ⟨hNRK hz.1, hz.2⟩), ← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun mU fun z hz =>
      half_point ω η oU hUN hHu (mem_HU_of hz.1.1 (im_zUp hz.2))
  have hcont : ContinuousOn (fun z => conj (ω.h z) * η.h z) (NA (s : ℂ)) :=
    (continuous_conj.comp_continuousOn ω.hh.continuousOn).mul η.hh.continuousOn
  have iL : IntegrableOn (fun z => conj (ω.h z) * η.h z) (NR (s : ℂ) ∩ zLo) :=
    ((hcont.mono hKN).integrableOn_compact hK).mono_set fun z hz => hNRK hz.1
  have iU : IntegrableOn (fun z => conj (ω.h z) * η.h z) (NR (s : ℂ) ∩ zUp) :=
    ((hcont.mono hKN).integrableOn_compact hK).mono_set fun z hz => hNRK hz.1
  have hNR : NR (s : ℂ) = (NR (s : ℂ) ∩ zLo) ∪ (NR (s : ℂ) ∩ zUp) := by
    ext z
    constructor
    · intro hz
      by_cases h : z.im ≤ 0
      · exact Or.inl ⟨hz, mem_zLo_of hz.2.1 h⟩
      · exact Or.inr ⟨hz, mem_zUp_of hz.2.1 (by push_neg at h; exact h.le)⟩
    · rintro (h | h) <;> exact h.1
  have hnull : volume ((NR (s : ℂ) ∩ zLo) ∩ (NR (s : ℂ) ∩ zUp)) = 0 :=
    measure_mono_null (fun z hz => (show z.im = 0 from le_antisymm (im_zLo hz.1.2) (im_zUp hz.2.2)))
      (volume_im_line 0)
  have hsplitNR : (∫ z in NR (s : ℂ), conj (ω.h z) * η.h z) =
      (∫ z in NR (s : ℂ) ∩ zLo, conj (ω.h z) * η.h z) + ∫ z in NR (s : ℂ) ∩ zUp, conj (ω.h z) * η.h z := by
    conv_lhs => rw [hNR]
    exact integral_union_ae hnull mU.nullMeasurableSet iL iU
  -- the line integral of `η.h`
  have hbc : Continuous (fun x : ℝ => ((bZ (x : ℂ) : ℝ) : ℂ)) :=
    continuous_ofReal.comp (bZ.continuous.comp continuous_ofReal)
  have hlin : (∫ x : ℝ in (8 * s / 3)..(3 / 8), ((1 - bZ (x : ℂ) : ℝ) : ℂ) * η.h x) +
      (∫ x : ℝ in (8 * s / 3)..(3 / 8), ((bZ (x : ℂ) : ℝ) : ℂ) * η.h x) =
      ∫ x : ℝ in (8 * s / 3)..(3 / 8), η.h x := by
    have hcl2 : ContinuousOn (fun x : ℝ => η.h x) (uIcc (8 * s / 3) (3 / 8)) := by
      rw [uIcc_of_le (by linarith)]; exact hcl
    have h1 : IntervalIntegrable (fun x : ℝ => ((1 - bZ (x : ℂ) : ℝ) : ℂ) * η.h x) volume
        (8 * s / 3) (3 / 8) :=
      ContinuousOn.intervalIntegrable ((continuous_ofReal.comp (continuous_const.sub
        (bZ.continuous.comp continuous_ofReal))).continuousOn.mul hcl2)
    have h2 : IntervalIntegrable (fun x : ℝ => ((bZ (x : ℂ) : ℝ) : ℂ) * η.h x) volume
        (8 * s / 3) (3 / 8) := ContinuousOn.intervalIntegrable (hbc.continuousOn.mul hcl2)
    rw [← intervalIntegral.integral_add h1 h2]
    refine integral_congr fun x _ => ?_
    push_cast; ring
  rw [hsplitNR]
  rw [← hΨL] at oz1 in2 cov1
  rw [← hΨU] at oz2 in1 cov2
  linear_combination -spz - spu + oz1 + oz2 + in1 + in2 - L1 - L2 - conj κ * hlin - cov1 - cov2
    + sumL + sumU

end NeckMain

end ArithCoh.Jorgenson.Degeneration.PairZero.Stokes
