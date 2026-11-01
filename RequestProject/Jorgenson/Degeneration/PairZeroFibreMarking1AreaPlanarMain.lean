module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AreaNeck

/-!
# The planar area identity on the plumbed genus-2 fibre

**Main theorem** `planar_area`: for planar forms `ω, η` on the fibre with parameter `τ`, if the
core period of `ω` vanishes, then

  `∫_{ERc} ω.f conj η.f + ∫_{NR τ} ω.h conj η.h
     = (i/2) (A₁(ω) conj B₁(η) − B₁(ω) conj A₁(η) − B₂(ω) conj A₂(η))`,

where `ERc` is the closed fundamental rectangle minus the two closed squares around the holes and
`NR τ` the neck region (`z` and `τ/z` in `[-3/8, 3/8]²`).

The proof combines Green's theorem on the exterior (`exterior_green`) and on the neck
(`neck_green`); the boundary integrals around the squares are matched by the affine changes of
variables `W = p₁ + z/16`, `W = p₂ + u/16` and the overlap compatibilities (`sq1_match`,
`sq2_match`); the constants of the primitive on the two overlap annuli produce the crossing
period `B₂(ω) = c₁ − c₂`, and the outer boundary the torus periods (`rectBdry_outer_conj`).
-/

@[expose] public noncomputable section

open Set Topology Filter Complex Metric MeasureTheory intervalIntegral
open scoped Interval ComplexConjugate

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero.Stokes

theorem rectBdry_add_mul {Φ₁ Φ₂ : ℂ → ℂ} {K : Set ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (h₁ : ContinuousOn Φ₁ K) (h₂ : ContinuousOn Φ₂ K) (hK : BdryIn K x₀ x₁ y₀ y₁) (c : ℂ) :
    rectBdry (fun W => Φ₁ W + c * Φ₂ W) x₀ x₁ y₀ y₁ =
      rectBdry Φ₁ x₀ x₁ y₀ y₁ + c * rectBdry Φ₂ x₀ x₁ y₀ y₁ := by
  have h := rectBdry_sub_mul h₁ h₂ hK (-c)
  simp only [neg_mul, sub_neg_eq_add] at h
  rw [h]

theorem edgeZ_subset_annulus : edgeZ ⊆ annulus 0 (1 / 4) 1 := fun z hz =>
  ⟨by simp only [sub_zero]; linarith [hz.1], by simp only [sub_zero]; linarith [hz.2]⟩

theorem norm_sq_lt_one {x y : ℝ} (hx : x ∈ Icc (-3 / 8 : ℝ) (3 / 8)) (hy : y ∈ Icc (-3 / 8 : ℝ) (3 / 8)) :
    ‖(x : ℂ) + y * I - 0‖ < 1 := by
  rw [sub_zero]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  have h1 : |x| ≤ 3 / 8 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have h2 : |y| ≤ 3 / 8 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  linarith

/-- The boundary integral of a function holomorphic on `1/4 < |z| < 1` around the neck square is
its circle integral at radius `1/2`. -/
theorem rectBdry_sqZ_circle {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ (annulus 0 (1 / 4) 1)) :
    rectBdry Φ (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) = ∮ z in C(0, 1 / 2), Φ z :=
  rectBdry_eq_circleIntegral (p := 0) (a := 1 / 4) (b := 1) (by norm_num) (by norm_num)
    (by norm_num) hΦ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx y hy => norm_sq_lt_one hx hy)

section Match

variable {τ : ℂ} (hτ0 : τ ≠ 0) (hτ : ‖τ‖ < 1 / 16) (η : PlanarForm τ) {F H : ℂ → ℂ}

theorem annulus_quarter_subset_NA (hτ : ‖τ‖ < 1 / 16) : annulus 0 (1 / 4) 1 ⊆ NA τ :=
  fun z hz => ⟨by linarith [hz.1], hz.2⟩

include hτ in
/-- **Matching the first square** with the neck square: `W = p₁ + z/16`. -/
theorem sq1_match {c₁ : ℂ} (hF1 : ∀ W ∈ An1, F W = H (16 * (W - Pt1)) + c₁)
    (hHc : ContinuousOn H (NA τ)) :
    rectBdry (fun W => conj (F W) * η.f W) (122 / 256) (134 / 256) (186 / 256) (198 / 256) =
      rectBdry (fun z => conj (H z) * η.h z) (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) +
        conj c₁ * η.A2 := by
  have ha := rectBdry_affine (fun W => conj (F W) * η.f W) Pt1 (1 / 16) (-3 / 8) (3 / 8)
    (-3 / 8) (3 / 8)
  rw [show (122 / 256 : ℝ) = Pt1.re + 1 / 16 * (-3 / 8) by simp; norm_num,
    show (134 / 256 : ℝ) = Pt1.re + 1 / 16 * (3 / 8) by simp; norm_num,
    show (186 / 256 : ℝ) = Pt1.im + 1 / 16 * (-3 / 8) by simp; norm_num,
    show (198 / 256 : ℝ) = Pt1.im + 1 / 16 * (3 / 8) by simp; norm_num, ha]
  have hc : ContinuousOn (fun z => conj (H z) * η.h z) edgeZ :=
    ((continuous_conj.comp_continuousOn hHc).mul η.hh.continuousOn).mono
      ((edgeZ_subset_annulus).trans (annulus_quarter_subset_NA hτ))
  have hc' : ContinuousOn η.h edgeZ :=
    η.hh.continuousOn.mono ((edgeZ_subset_annulus).trans (annulus_quarter_subset_NA hτ))
  rw [rectBdry_congr (Φ₂ := fun z => 16 * (conj (H z) * η.h z + conj c₁ * η.h z)) bdryIn_edgeZ,
    rectBdry_const_mul, rectBdry_add_mul hc hc' bdryIn_edgeZ,
    rectBdry_sqZ_circle (η.hh.mono (annulus_quarter_subset_NA hτ))]
  · simp only [PlanarForm.A2]
    push_cast
    ring
  · intro z hz
    have h1 : 1 / 4 < ‖z‖ := by linarith [hz.1]
    have h2 : ‖z‖ < 1 := by linarith [hz.2]
    have hW : Pt1 + ((1 / 16 : ℝ) : ℂ) * z ∈ An1 := by
      have : ‖Pt1 + ((1 / 16 : ℝ) : ℂ) * z - Pt1‖ = ‖z‖ / 16 := by
        rw [add_sub_cancel_left, norm_mul]; norm_num; ring
      exact ⟨by rw [this]; linarith [hz.1], by rw [this]; linarith [hz.2]⟩
    rw [hF1 _ hW, η.comp₁ z h1 h2]
    push_cast
    rw [show (16 : ℂ) * (Pt1 + 1 / 16 * z - Pt1) = z by ring, map_add]
    ring

include hτ0 hτ in
/-- **Matching the second square** with the inverted neck square: `W = p₂ + u/16`. -/
theorem sq2_match {c₂ : ℂ} (hF2 : ∀ W ∈ An2, F W = H (τ / (16 * (W - Pt2))) + c₂)
    (hHd : DifferentiableOn ℂ H (NA τ)) :
    rectBdry (fun W => conj (F W) * η.f W) (250 / 256) (262 / 256) (186 / 256) (198 / 256) =
      rectBdry (fun u => conj (H (τ / u)) * η.h (τ / u) * (-(τ / u ^ 2)))
        (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) - conj c₂ * η.A2 := by
  have ha := rectBdry_affine (fun W => conj (F W) * η.f W) Pt2 (1 / 16) (-3 / 8) (3 / 8)
    (-3 / 8) (3 / 8)
  rw [show (250 / 256 : ℝ) = Pt2.re + 1 / 16 * (-3 / 8) by simp; norm_num,
    show (262 / 256 : ℝ) = Pt2.re + 1 / 16 * (3 / 8) by simp; norm_num,
    show (186 / 256 : ℝ) = Pt2.im + 1 / 16 * (-3 / 8) by simp; norm_num,
    show (198 / 256 : ℝ) = Pt2.im + 1 / 16 * (3 / 8) by simp; norm_num, ha]
  -- holomorphy of the pulled-back functions on `1/4 < |u| < 1`
  have hinv : ∀ u ∈ annulus (0 : ℂ) (1 / 4) 1, u ≠ 0 ∧ τ / u ∈ NA τ := by
    intro u hu
    have h1 : 1 / 4 < ‖u‖ := by simpa using hu.1
    have h2 : ‖u‖ < 1 := by simpa using hu.2
    exact ⟨norm_pos_iff.mp (by linarith), inv_mem_NA hτ0 hτ h1 h2⟩
  have hdη : DifferentiableOn ℂ (fun u => η.h (τ / u) * (-(τ / u ^ 2))) (annulus 0 (1 / 4) 1) := by
    intro u hu
    obtain ⟨h0, hA⟩ := hinv u hu
    have hd1 : DifferentiableAt ℂ (fun u => η.h (τ / u)) u :=
      ((η.hh _ hA).differentiableAt ((isOpen_annulus 0 ‖τ‖ 1).mem_nhds hA)).comp u
        (hasDerivAt_inv_tau τ h0).differentiableAt
    exact (hd1.mul (hasDerivAt_neg_tau_sq τ h0).differentiableAt).differentiableWithinAt
  have hcH : ContinuousOn (fun u => conj (H (τ / u))) (annulus 0 (1 / 4) 1) := by
    intro u hu
    obtain ⟨h0, hA⟩ := hinv u hu
    have : ContinuousAt (fun u => H (τ / u)) u :=
      ((hHd _ hA).differentiableAt ((isOpen_annulus 0 ‖τ‖ 1).mem_nhds hA)).continuousAt.comp
        (hasDerivAt_inv_tau τ h0).continuousAt
    exact (continuous_conj.continuousAt.comp this).continuousWithinAt
  have hc : ContinuousOn (fun u => conj (H (τ / u)) * η.h (τ / u) * (-(τ / u ^ 2))) edgeZ := by
    have := hcH.mul hdη.continuousOn
    refine (this.congr fun u _ => ?_).mono edgeZ_subset_annulus
    simp only [Pi.mul_apply]; ring
  have hc' : ContinuousOn (fun u => η.h (τ / u) * (-(τ / u ^ 2))) edgeZ :=
    hdη.continuousOn.mono edgeZ_subset_annulus
  rw [rectBdry_congr (Φ₂ := fun u => 16 * (conj (H (τ / u)) * η.h (τ / u) * (-(τ / u ^ 2)) +
      conj c₂ * (η.h (τ / u) * (-(τ / u ^ 2))))) bdryIn_edgeZ,
    rectBdry_const_mul, rectBdry_add_mul hc hc' bdryIn_edgeZ, rectBdry_sqZ_circle hdη,
    circleIntegral_inversion η.h hτ0 (by norm_num : (0 : ℝ) < 1 / 2),
    show ‖τ‖ / (1 / 2) = 2 * ‖τ‖ by ring, ← circle_NA_invariance hτ0 hτ η.hh]
  · simp only [PlanarForm.A2]
    push_cast
    ring
  · intro u hu
    have h1 : 1 / 4 < ‖u‖ := by linarith [hu.1]
    have h2 : ‖u‖ < 1 := by linarith [hu.2]
    have hW : Pt2 + ((1 / 16 : ℝ) : ℂ) * u ∈ An2 := by
      have : ‖Pt2 + ((1 / 16 : ℝ) : ℂ) * u - Pt2‖ = ‖u‖ / 16 := by
        rw [add_sub_cancel_left, norm_mul]; norm_num; ring
      exact ⟨by rw [this]; linarith [hu.1], by rw [this]; linarith [hu.2]⟩
    have hcomp := η.comp₂ u h1 h2
    rw [hF2 _ hW]
    push_cast at hcomp ⊢
    rw [show (16 : ℂ) * (Pt2 + 1 / 16 * u - Pt2) = u by ring, map_add]
    have hf : η.f (Pt2 + 1 / 16 * u) = 16 * (η.h (τ / u) * -(τ / u ^ 2)) := by
      rw [hcomp]; ring
    rw [hf]
    ring

end Match

/-! ### The planar area identity -/

/-- **The area identity on the plumbed genus-2 fibre (planar form).** For planar forms `ω`, `η`
on the fibre with parameter `τ`, if the core period of `ω` vanishes then
`∫_{ERc} ω.f conj η.f + ∫_{NR} ω.h conj η.h =
  (i/2)(A₁(ω) conj B₁(η) − B₁(ω) conj A₁(η) − B₂(ω) conj A₂(η))`, where `B₂` closes the crossing
arc by any `C¹` neck path `γ` from `z = 1/2` to `z = 2τ`. -/
theorem planar_area {τ : ℂ} (hτ0 : τ ≠ 0) (hτ : ‖τ‖ < 1 / 16) (ω η : PlanarForm τ)
    (hA : ω.A2 = 0) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (hγ0 : γ 0 = 1 / 2) (hγ1 : γ 1 = 2 * τ)
    (hγm : MapsTo γ (Icc 0 1) (NA τ)) :
    (∫ W in ERc, ω.f W * conj (η.f W)) + (∫ z in NR τ, ω.h z * conj (η.h z)) =
      (I / 2) * (ω.A1 * conj η.B1 - ω.B1 * conj η.A1 - ω.B2 γ * conj η.A2) := by
  have ht : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
  obtain ⟨H, hH⟩ := annulus_primitive (p := 0) (a := ‖τ‖) (b := 1) (r := 1 / 2) ht
    (by linarith) (by norm_num) ω.hh hA
  obtain ⟨F, c₁, c₂, hF, hF1, hF2⟩ := exists_global_primitive ω.hf
    (H₁ := fun W => H (16 * (W - Pt1))) (H₂ := fun W => H (τ / (16 * (W - Pt2))))
    (fun W hW => hasDerivAt_H₁ hτ ω hH hW) (fun W hW => hasDerivAt_H₂ hτ0 hτ ω hH hW)
  have hB2 : ω.B2 γ = c₁ - c₂ := by
    unfold PlanarForm.B2
    rw [crossing_ftc ω hF, path_ftc hγ hγm hH ω.hh.continuousOn, hγ0, hγ1]
    have m1 : Pt1 + 1 / 32 ∈ An1 := by
      have : ‖Pt1 + 1 / 32 - Pt1‖ = 1 / 32 := by rw [add_sub_cancel_left]; norm_num
      exact ⟨by rw [this]; norm_num, by rw [this]; norm_num⟩
    have m2 : Pt2 + 1 / 32 ∈ An2 := by
      have : ‖Pt2 + 1 / 32 - Pt2‖ = 1 / 32 := by rw [add_sub_cancel_left]; norm_num
      exact ⟨by rw [this]; norm_num, by rw [this]; norm_num⟩
    rw [hF1 _ m1, hF2 _ m2, add_sub_cancel_left, add_sub_cancel_left]
    rw [show (16 : ℂ) * (1 / 32) = 1 / 2 by norm_num, show τ / (1 / 2) = 2 * τ by
      field_simp]
    ring
  have hHd : DifferentiableOn ℂ H (NA τ) := fun z hz =>
    (hH z hz).differentiableAt.differentiableWithinAt
  have hW := exterior_green ω η hF
  have hN := neck_green hτ0 hτ ω η hH
  rw [sq1_match hτ η hF1 hHd.continuousOn, sq2_match hτ0 hτ η hF2 hHd,
    rectBdry_outer_conj ω η hF] at hW
  set X := ∫ W in ERc, conj (ω.f W) * η.f W
  set Y := ∫ z in NR τ, conj (ω.h z) * η.h z
  have key : 2 * I * (X + Y) = conj ω.A1 * η.B1 - conj ω.B1 * η.A1 - conj (ω.B2 γ) * η.A2 := by
    rw [hB2, map_sub]
    linear_combination -hW - hN
  have hX : (∫ W in ERc, ω.f W * conj (η.f W)) = conj X := by
    rw [← integral_conj]; congr 1; funext W; simp [mul_comm]
  have hY : (∫ z in NR τ, ω.h z * conj (η.h z)) = conj Y := by
    rw [← integral_conj]; congr 1; funext z; simp [mul_comm]
  have kc := congrArg conj key
  simp only [map_mul, map_sub, map_add, map_ofNat, Complex.conj_I, Complex.conj_conj] at kc
  rw [hX, hY]
  linear_combination (I / 2) * kc + (conj X + conj Y) * Complex.I_sq

end ArithCoh.Jorgenson.Degeneration.PairZero.Stokes
