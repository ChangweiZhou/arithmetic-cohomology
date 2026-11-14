module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AreaPlanar
public import RequestProject.Theta.Surface.PartitionIndependence

/-!
# The area identity on the plumbed genus-2 fibre, in planar form (neck part)

The neck region `NR τ` is the set of neck points `z` with `z` and `τ / z` both in the closed square
`[-3/8, 3/8]²` (the neck images of the two squares around the holes). For a primitive `H` of `ω.h`
on the neck and `Ψ = conj H · η.h`, a radial bump `bZ` splits `Ψ = (1 - bZ) Ψ + bZ Ψ`: the first
part lives on the `z`-square, the second, after the substitution `z = τ / u`, on the `u`-square.
Green's theorem on both squares gives (`neck_green`)

  `rectBdry Ψ (z-square) + rectBdry (Ψ(τ/u) · (-τ/u²)) (u-square) = 2i ∫_{NR} conj (ω.h) · η.h`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex Metric MeasureTheory intervalIntegral
open scoped Interval ComplexConjugate

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero.Stokes

/-- The neck region. -/
def NR (τ : ℂ) : Set ℂ := {z | z ∈ NA τ ∧ z ∈ cSqZ ∧ τ / z ∈ cSqZ}

/-- The inverted neck region. -/
def NRu (τ : ℂ) : Set ℂ := {u | u ≠ 0 ∧ τ / u ∈ NR τ}

/-- The open set of `u ≠ 0` with `τ / u` in the neck. -/
def NU (τ : ℂ) : Set ℂ := {u | u ≠ 0 ∧ τ / u ∈ NA τ}

/-! ### Elementary estimates on the square -/

theorem norm_le_of_cSqZ {z : ℂ} (h : z ∈ cSqZ) : ‖z‖ ≤ 3 / 4 := by
  rw [mem_reProdIm, mem_Icc, mem_Icc] at h
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  have h1 : |z.re| ≤ 3 / 8 := abs_le.mpr ⟨by linarith [h.1.1], h.1.2⟩
  have h2 : |z.im| ≤ 3 / 8 := abs_le.mpr ⟨by linarith [h.2.1], h.2.2⟩
  linarith

theorem cSqZ_eq : cSqZ = Icc ((0 : ℂ).re - 3 / 8) ((0 : ℂ).re + 3 / 8) ×ℂ
    Icc ((0 : ℂ).im - 3 / 8) ((0 : ℂ).im + 3 / 8) := by
  simp only [zero_re, zero_im, zero_sub, zero_add]; norm_num [cSqZ]

theorem lt_norm_of_not_cSqZ {z : ℂ} (h : z ∉ cSqZ) : 3 / 8 < ‖z‖ := by
  have := lt_norm_of_not_mem_sq (p := 0) (a := 3 / 8) (W := z) (by rwa [← cSqZ_eq])
  simpa using this

theorem measurableSet_NR (τ : ℂ) : MeasurableSet (NR τ) :=
  (isOpen_annulus 0 ‖τ‖ 1).measurableSet.inter ((measurableSet_rect _ _ _ _).inter
    ((measurable_const.div measurable_id) (measurableSet_rect _ _ _ _)))

theorem measurableSet_NRu (τ : ℂ) : MeasurableSet (NRu τ) :=
  (measurableSet_singleton 0).compl.inter ((measurable_const.div measurable_id) (measurableSet_NR τ))

theorem NR_subset_cSqZ (τ : ℂ) : NR τ ⊆ cSqZ := fun _ h => h.2.1

theorem NRu_subset_cSqZ {τ : ℂ} (hτ0 : τ ≠ 0) : NRu τ ⊆ cSqZ := by
  intro u hu
  have := hu.2.2.2
  rwa [div_div_cancel₀ hτ0] at this

theorem isOpen_NU {τ : ℂ} : IsOpen (NU τ) := by
  have h := (continuousOn_const.div continuousOn_id (fun u (hu : u ∈ {u : ℂ | u ≠ 0}) => hu)
    : ContinuousOn (fun u : ℂ => τ / u) {u | u ≠ 0}).isOpen_inter_preimage isOpen_ne
    (isOpen_annulus 0 ‖τ‖ 1)
  convert h using 1

section Neck

variable {τ : ℂ} (hτ0 : τ ≠ 0) (hτ : ‖τ‖ < 1 / 16)

include hτ in
theorem norm_lt_fifth_of_cSqZ_not_NR {z : ℂ} (hz : z ∈ cSqZ) (hn : z ∉ NR τ) : ‖z‖ < 1 / 5 := by
  have hz1 : ‖z‖ < 1 := by linarith [norm_le_of_cSqZ hz]
  by_cases hA : z ∈ NA τ
  · have hq : τ / z ∉ cSqZ := fun h => hn ⟨hA, hz, h⟩
    have h0 : z ≠ 0 := by
      rintro rfl; apply hq; rw [div_zero, mem_reProdIm]; norm_num
    have h1 := lt_norm_of_not_cSqZ hq
    have hzp : 0 < ‖z‖ := norm_pos_iff.mpr h0
    rw [norm_div, lt_div_iff₀ hzp] at h1
    nlinarith
  · have : ¬ (‖τ‖ < ‖z‖) := fun h => hA ⟨by simpa using h, by simpa using hz1⟩
    push_neg at this
    linarith

include hτ0 hτ in
theorem norm_lt_three_of_cSqZ_not_NRu {u : ℂ} (hu : u ∈ cSqZ) (hn : u ∉ NRu τ) :
    ‖u‖ < 3 * ‖τ‖ := by
  have ht : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
  by_cases h0 : u = 0
  · rw [h0, norm_zero]; linarith
  have hu1 : ‖u‖ < 1 := by linarith [norm_le_of_cSqZ hu]
  have hup : 0 < ‖u‖ := norm_pos_iff.mpr h0
  have hnr : τ / u ∉ NR τ := fun h => hn ⟨h0, h⟩
  by_cases hA : τ / u ∈ NA τ
  · have hq : τ / u ∉ cSqZ := fun h => hnr ⟨hA, h, by rwa [div_div_cancel₀ hτ0]⟩
    have h1 := lt_norm_of_not_cSqZ hq
    rw [norm_div, lt_div_iff₀ hup] at h1
    nlinarith
  · have hgt : ‖τ‖ < ‖τ / u‖ := by
      rw [norm_div, lt_div_iff₀ hup]; nlinarith
    have : ¬ (‖τ / u‖ < 1) := fun h => hA ⟨by simpa using hgt, by simpa using h⟩
    push_neg at this
    rw [norm_div, le_div_iff₀ hup] at this
    linarith

end Neck

/-! ### The radial bump -/

/-- The radial bump in the neck (`= 1` on `|z| ≤ 1/5`, `= 0` for `|z| ≥ 1/3`). -/
def bZ : ContDiffBump (0 : ℂ) := ⟨1 / 5, 1 / 3, by norm_num, by norm_num⟩

theorem bZ_one {z : ℂ} (h : ‖z‖ ≤ 1 / 5) : bZ z = 1 :=
  bZ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; simpa [bZ] using h)

theorem bZ_zero {z : ℂ} (h : 1 / 3 ≤ ‖z‖) : bZ z = 0 :=
  bZ.zero_of_le_dist (by rw [dist_zero_right]; simpa [bZ] using h)

open scoped Classical in
/-- The outer part `(1 - bZ) Ψ`, extended by zero. -/
def outerPart (τ : ℂ) (Ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z ∈ NA τ then ((1 - bZ z : ℝ) : ℂ) * Ψ z else 0

open scoped Classical in
/-- The inner part `bZ Ψ`, pulled back by `z = τ / u` as a `1`-form coefficient, extended by
zero. -/
def innerPart (τ : ℂ) (Ψ : ℂ → ℂ) (u : ℂ) : ℂ :=
  if u ∈ NU τ then ((bZ (τ / u) : ℝ) : ℂ) * Ψ (τ / u) * (-(τ / u ^ 2)) else 0

/-- `bZ Ψ`. -/
def bPart (Ψ : ℂ → ℂ) (z : ℂ) : ℂ := ((bZ z : ℝ) : ℂ) * Ψ z

theorem hasDerivAt_inv_tau (τ : ℂ) {u : ℂ} (hu : u ≠ 0) :
    HasDerivAt (fun v => τ / v) (-(τ / u ^ 2)) u := by
  rw [show -(τ / u ^ 2) = (0 * u - τ * 1) / u ^ 2 by ring]
  exact (hasDerivAt_const u τ).div (hasDerivAt_id u) hu

theorem hasDerivAt_neg_tau_sq (τ : ℂ) {u : ℂ} (hu : u ≠ 0) :
    HasDerivAt (fun v => -(τ / v ^ 2)) (2 * τ / u ^ 3) u := by
  have h := ((hasDerivAt_const u τ).div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu)).neg
  convert h using 1
  field_simp
  ring

section Smooth

variable {τ : ℂ} (hτ0 : τ ≠ 0) (hτ : ‖τ‖ < 1 / 16) {Ψ : ℂ → ℂ}

theorem outerPart_eq_zero {z : ℂ} (hz : ‖z‖ < 1 / 5) : outerPart τ Ψ z = 0 := by
  unfold outerPart
  split_ifs
  · rw [bZ_one hz.le]; simp
  · rfl

theorem innerPart_eq_zero {u : ℂ} (hu : ‖u‖ < 3 * ‖τ‖) : innerPart τ Ψ u = 0 := by
  unfold innerPart
  split_ifs with h
  · have hup : 0 < ‖u‖ := norm_pos_iff.mpr h.1
    have : 1 / 3 ≤ ‖τ / u‖ := by
      rw [norm_div, le_div_iff₀ hup]; linarith
    rw [bZ_zero this]; simp
  · rfl

include hτ in
theorem cSqZ_subset_UZ : cSqZ ⊆ NA τ ∪ ball 0 (1 / 5) := by
  intro z hz
  by_cases h : ‖τ‖ < ‖z‖
  · exact Or.inl ⟨by simpa using h, by simpa using (norm_le_of_cSqZ hz).trans_lt (by norm_num)⟩
  · push_neg at h
    exact Or.inr (by rw [mem_ball, dist_zero_right]; linarith)

include hτ0 hτ in
theorem cSqZ_subset_UU : cSqZ ⊆ NU τ ∪ ball 0 (3 * ‖τ‖) := by
  intro u hu
  have ht : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
  by_cases h0 : u = 0
  · right; rw [h0, mem_ball, dist_self]; linarith
  have hup : 0 < ‖u‖ := norm_pos_iff.mpr h0
  have hu1 : ‖u‖ < 1 := by linarith [norm_le_of_cSqZ hu]
  by_cases h : ‖τ / u‖ < 1
  · refine Or.inl ⟨h0, ?_, by simpa using h⟩
    simp only [sub_zero]
    rw [norm_div, lt_div_iff₀ hup]; nlinarith
  · push_neg at h
    rw [norm_div, le_div_iff₀ hup] at h
    right; rw [mem_ball, dist_zero_right]; linarith

theorem contDiffOn_outerPart (hΨ : ContDiffOn ℝ 1 Ψ (NA τ)) :
    ContDiffOn ℝ 1 (outerPart τ Ψ) (NA τ ∪ ball 0 (1 / 5)) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases hA : z ∈ NA τ
  · have he : outerPart τ Ψ =ᶠ[𝓝 z] fun z => ((1 - bZ z : ℝ) : ℂ) * Ψ z := by
      filter_upwards [(isOpen_annulus 0 ‖τ‖ 1).mem_nhds hA] with z' hz'
      rw [outerPart, if_pos hz']
    exact ((ofRealCLM.contDiff.comp (contDiff_const.sub bZ.contDiff)).contDiffAt.mul
      ((hΨ z hA).contDiffAt ((isOpen_annulus 0 ‖τ‖ 1).mem_nhds hA))).congr_of_eventuallyEq he
  · have hb : z ∈ ball (0 : ℂ) (1 / 5) := hz.resolve_left hA
    have he : outerPart τ Ψ =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds hb] with z' hz'
      exact outerPart_eq_zero (by simpa using hz')
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem contDiffOn_innerPart (hΨ : ContDiffOn ℝ 1 Ψ (NA τ)) :
    ContDiffOn ℝ 1 (innerPart τ Ψ) (NU τ ∪ ball 0 (3 * ‖τ‖)) := by
  intro u hu
  apply ContDiffAt.contDiffWithinAt
  by_cases hN : u ∈ NU τ
  · have he : innerPart τ Ψ =ᶠ[𝓝 u] fun u => ((bZ (τ / u) : ℝ) : ℂ) * Ψ (τ / u) * (-(τ / u ^ 2)) := by
      filter_upwards [isOpen_NU.mem_nhds hN] with u' hu'
      rw [innerPart, if_pos hu']
    have hφ : ContDiffAt ℝ 1 (fun v : ℂ => τ / v) u :=
      ((contDiffAt_const.div contDiffAt_id hN.1).restrict_scalars ℝ)
    have hψ : ContDiffAt ℝ 1 (fun v : ℂ => -(τ / v ^ 2)) u :=
      (((contDiffAt_const.div ((contDiff_id (𝕜 := ℂ)).pow 2).contDiffAt
        (pow_ne_zero 2 hN.1)).neg).restrict_scalars ℝ)
    have hΨφ : ContDiffAt ℝ 1 (fun v => Ψ (τ / v)) u :=
      ((hΨ _ hN.2).contDiffAt ((isOpen_annulus 0 ‖τ‖ 1).mem_nhds hN.2)).comp u hφ
    have hb : ContDiffAt ℝ 1 (fun v => ((bZ (τ / v) : ℝ) : ℂ)) u :=
      (ofRealCLM.contDiff.comp bZ.contDiff).contDiffAt.comp u hφ
    exact ((hb.mul hΨφ).mul hψ).congr_of_eventuallyEq he
  · have hb : u ∈ ball (0 : ℂ) (3 * ‖τ‖) := hu.resolve_left hN
    have he : innerPart τ Ψ =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds hb] with u' hu'
      exact innerPart_eq_zero (by simpa using hu')
    exact contDiffAt_const.congr_of_eventuallyEq he

end Smooth

/-! ### Boundary edges -/

/-- The edge set of the neck square. -/
def edgeZ : Set ℂ := {z | 3 / 8 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 4}

theorem bdryIn_edgeZ : BdryIn edgeZ (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) := by
  have h := bdryIn_sq_gen (K := edgeZ) (p := 0) (a := 3 / 8) (by norm_num) (by
    intro W hW hn
    refine ⟨by simpa using hn, norm_le_of_cSqZ (by rw [cSqZ_eq]; exact hW)⟩)
  simp only [zero_re, zero_im, zero_sub, zero_add] at h
  norm_num at h ⊢
  exact h

/-! ### Green's theorem on the neck -/

section NeckGreen

variable {τ : ℂ} (hτ0 : τ ≠ 0) (hτ : ‖τ‖ < 1 / 16) (ω η : PlanarForm τ) {H : ℂ → ℂ}
  (hH : ∀ z ∈ NA τ, HasDerivAt H (ω.h z) z)

include hτ0 hτ hH in
/-- **Green's theorem on the neck region.** -/
theorem neck_green :
    rectBdry (fun z => conj (H z) * η.h z) (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) +
      rectBdry (fun u => conj (H (τ / u)) * η.h (τ / u) * (-(τ / u ^ 2)))
        (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) =
      2 * I * ∫ z in NR τ, conj (ω.h z) * η.h z := by
  have ht : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
  set Ψ : ℂ → ℂ := fun z => conj (H z) * η.h z with hΨdef
  have hHd : DifferentiableOn ℂ H (NA τ) := fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  have hΨ : ContDiffOn ℝ 1 Ψ (NA τ) := contDiffOn_conj_mul (isOpen_annulus 0 ‖τ‖ 1) hHd η.hh
  have h1 := contDiffOn_outerPart hΨ
  have h2 := contDiffOn_innerPart hΨ
  have hU1 : IsOpen (NA τ ∪ ball (0 : ℂ) (1 / 5)) := (isOpen_annulus 0 ‖τ‖ 1).union isOpen_ball
  have hU2 : IsOpen (NU τ ∪ ball (0 : ℂ) (3 * ‖τ‖)) := isOpen_NU.union isOpen_ball
  have g1 := rectBdry_eq_area hU1 h1 (by norm_num) (by norm_num) (cSqZ_subset_UZ hτ)
  have g2 := rectBdry_eq_area hU2 h2 (by norm_num) (by norm_num) (cSqZ_subset_UU hτ0 hτ)
  -- boundary values
  have e1 : rectBdry (outerPart τ Ψ) (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) =
      rectBdry Ψ (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) := by
    apply rectBdry_congr bdryIn_edgeZ
    intro z hz
    have hA : z ∈ NA τ := ⟨by simp only [sub_zero]; linarith [hz.1], by simp only [sub_zero]; linarith [hz.2]⟩
    rw [outerPart, if_pos hA, bZ_zero (by linarith [hz.1])]
    simp
  have e2 : rectBdry (innerPart τ Ψ) (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) =
      rectBdry (fun u => conj (H (τ / u)) * η.h (τ / u) * (-(τ / u ^ 2)))
        (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) := by
    apply rectBdry_congr bdryIn_edgeZ
    intro u hu
    have hup : 0 < ‖u‖ := by linarith [hu.1]
    have h0 : u ≠ 0 := norm_pos_iff.mp hup
    have hsm : ‖τ / u‖ ≤ 1 / 6 := by
      rw [norm_div, div_le_iff₀ hup]; nlinarith [hu.1]
    have hN : u ∈ NU τ := by
      refine ⟨h0, ?_, ?_⟩ <;> simp only [sub_zero]
      · rw [norm_div, lt_div_iff₀ hup]; nlinarith [hu.2]
      · linarith
    rw [innerPart, if_pos hN, bZ_one (by linarith)]
    simp [hΨdef]
  rw [← e1, ← e2, g1, g2]
  -- the outer part lives on the neck region
  have hz1 : (∫ z in cSqZ, lam (fderiv ℝ (outerPart τ Ψ) z)) =
      ∫ z in NR τ, lam (fderiv ℝ (outerPart τ Ψ) z) := by
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero (measurableSet_rect _ _ _ _)
      (NR_subset_cSqZ τ)
    intro z hz
    have hn := norm_lt_fifth_of_cSqZ_not_NR hτ hz.1 hz.2
    have he : outerPart τ Ψ =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0 : ℂ) (1 / 5) by simpa using hn)]
        with z' hz'
      exact outerPart_eq_zero (by simpa using hz')
    rw [he.fderiv_eq, fderiv_const_apply]
    simp [lam]
  have hz2 : (∫ u in cSqZ, lam (fderiv ℝ (innerPart τ Ψ) u)) =
      ∫ u in NRu τ, lam (fderiv ℝ (innerPart τ Ψ) u) := by
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero (measurableSet_rect _ _ _ _)
      (NRu_subset_cSqZ hτ0)
    intro u hu
    have hn := norm_lt_three_of_cSqZ_not_NRu hτ0 hτ hu.1 hu.2
    have he : innerPart τ Ψ =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds (show u ∈ ball (0 : ℂ) (3 * ‖τ‖) by simpa using hn)]
        with u' hu'
      exact innerPart_eq_zero (by simpa using hu')
    rw [he.fderiv_eq, fderiv_const_apply]
    simp [lam]
  rw [hz1, hz2]
  -- the substitution `z = τ / u`
  have hbP : ContDiffOn ℝ 1 (bPart Ψ) (NA τ) :=
    (ofRealCLM.contDiff.comp bZ.contDiff).contDiffOn.mul hΨ
  have hcv : (∫ z in NR τ, lam (fderiv ℝ (bPart Ψ) z)) =
      ∫ u in NRu τ, lam (fderiv ℝ (innerPart τ Ψ) u) := by
    have himg : (fun u => τ / u) '' NRu τ = NR τ := by
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu.2
      · intro hz
        have hz0 : z ≠ 0 := by
          intro h; have := hz.1.1; rw [h] at this; simp at this; linarith [norm_nonneg τ]
        refine ⟨τ / z, ⟨div_ne_zero hτ0 hz0, ?_⟩, div_div_cancel₀ hτ0⟩
        rw [div_div_cancel₀ hτ0]; exact hz
    have hinj : InjOn (fun u => τ / u) (NRu τ) := by
      intro u hu v hv h
      have := congrArg (fun w => τ / w) h
      simp only [div_div_cancel₀ hτ0] at this
      exact this
    have hder : ∀ u ∈ NRu τ, HasFDerivWithinAt (fun u => τ / u)
        ((ContinuousLinearMap.toSpanSingleton ℂ (-(τ / u ^ 2))).restrictScalars ℝ) (NRu τ) u :=
      fun u hu => ((hasDerivAt_inv_tau τ hu.1).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_NRu τ) hder
      hinj]
    refine setIntegral_congr_fun (measurableSet_NRu τ) fun u hu => ?_
    have hN : u ∈ NU τ := ⟨hu.1, hu.2.1⟩
    have he : innerPart τ Ψ =ᶠ[𝓝 u] fun v => bPart Ψ (τ / v) * (-(τ / v ^ 2)) := by
      filter_upwards [isOpen_NU.mem_nhds hN] with v hv
      rw [innerPart, if_pos hv, bPart]
    have hdiff : DifferentiableAt ℝ (bPart Ψ) (τ / u) :=
      (hbP.differentiableOn one_ne_zero _ hu.2.1).differentiableAt
        ((isOpen_annulus 0 ‖τ‖ 1).mem_nhds hu.2.1)
    rw [he.fderiv_eq, lam_comp_mul hdiff.hasFDerivAt (hasDerivAt_inv_tau τ hu.1)
      (hasDerivAt_neg_tau_sq τ hu.1), ArithCoh.Theta.det_restrictScalars_toSpanSingleton,
      abs_of_nonneg (Complex.normSq_nonneg _), Complex.real_smul, Complex.normSq_eq_conj_mul_self]
    ring
  rw [← hcv]
  -- recombining the two parts
  have hK : IsCompact {z : ℂ | ‖z‖ ≤ 3 / 4 ∧ 4 / 3 * ‖τ‖ ≤ ‖z‖} := by
    have : {z : ℂ | ‖z‖ ≤ 3 / 4 ∧ 4 / 3 * ‖τ‖ ≤ ‖z‖} =
        closedBall 0 (3 / 4) ∩ {z | 4 / 3 * ‖τ‖ ≤ ‖z‖} := by
      ext z; simp [mem_closedBall, dist_zero_right]
    rw [this]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hKN : {z : ℂ | ‖z‖ ≤ 3 / 4 ∧ 4 / 3 * ‖τ‖ ≤ ‖z‖} ⊆ NA τ := by
    intro z hz
    exact ⟨by simp only [sub_zero]; linarith [hz.2], by simp only [sub_zero]; linarith [hz.1]⟩
  have hNRK : NR τ ⊆ {z : ℂ | ‖z‖ ≤ 3 / 4 ∧ 4 / 3 * ‖τ‖ ≤ ‖z‖} := by
    intro z hz
    refine ⟨norm_le_of_cSqZ hz.2.1, ?_⟩
    have hzp : 0 < ‖z‖ := by have := hz.1.1; simp only [sub_zero] at this; linarith
    have := norm_le_of_cSqZ hz.2.2
    rw [norm_div, div_le_iff₀ hzp] at this
    linarith
  have i1 : IntegrableOn (fun z => lam (fderiv ℝ (outerPart τ Ψ) z)) (NR τ) :=
    (integrableOn_lam hU1 h1 (isCompact_rect _ _ _ _) (cSqZ_subset_UZ hτ)).mono_set
      (NR_subset_cSqZ τ)
  have i2 : IntegrableOn (fun z => lam (fderiv ℝ (bPart Ψ) z)) (NR τ) :=
    (integrableOn_lam (isOpen_annulus 0 ‖τ‖ 1) hbP hK hKN).mono_set hNRK
  rw [← integral_add i1 i2, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_NR τ) fun z hz => ?_
  have hA := hz.1
  have hnA : NA τ ∈ 𝓝 z := (isOpen_annulus 0 ‖τ‖ 1).mem_nhds hA
  have he : outerPart τ Ψ =ᶠ[𝓝 z] fun z => ((1 - bZ z : ℝ) : ℂ) * Ψ z := by
    filter_upwards [hnA] with z' hz'
    rw [outerPart, if_pos hz']
  have hd1 : DifferentiableAt ℝ (fun z => ((1 - bZ z : ℝ) : ℂ) * Ψ z) z :=
    ((ofRealCLM.contDiff.comp (contDiff_const.sub bZ.contDiff)).contDiffAt.mul
      ((hΨ z hA).contDiffAt hnA)).differentiableAt one_ne_zero
  have hd2 : DifferentiableAt ℝ (bPart Ψ) z :=
    (hbP.differentiableOn one_ne_zero _ hA).differentiableAt hnA
  have hsum : (fun z => ((1 - bZ z : ℝ) : ℂ) * Ψ z) + bPart Ψ = Ψ := by
    funext w; simp only [Pi.add_apply, bPart]; push_cast; ring
  rw [he.fderiv_eq, ← lam_add, ← fderiv_add hd1 hd2]
  rw [hsum]
  have hG : HasDerivAt η.h (deriv η.h z) z :=
    ((η.hh z hA).differentiableAt hnA).hasDerivAt
  rw [hΨdef, lam_conj_mul (hH z hA) hG]
  ring

end NeckGreen

end ArithCoh.Jorgenson.Degeneration.PairZero.Stokes
