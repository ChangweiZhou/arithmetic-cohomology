module

public import RequestProject.Jorgenson.Gluing.ExteriorTransferQM

/-!
# The exterior transfer, part 13: the reverse transfer (T5/T6)

For a smooth section `g` of the base spin line, `revSection g` is the smooth section of the
plumbing spin line with

* exterior coefficients `g_c` (`inl c`);
* neck coefficient `λ₁(z) g_{e₁}(z) + λ₂(z) (τ / (z √(-τ))) g_{e₂}(τ/z)` (`λ₁ + λ₂ = 1`,
  `λ₁ = 1` near the outer end `|z| ≥ m₂`, `λ₁ = 0` near the inner end `|z| ≤ m₁`, with
  `ρ₁ < m₁ < m₂ < ρ₂`).

Its transfer agrees with `g` outside the cap disks (`coeff_transfer_revSection`): on every base
chart, `E (revSection g) = g` near every point outside `{|u| ≤ m₂}` (first marked chart) and
`{|w| ≤ |τ|/m₁}` (second marked chart).
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold Real
open Set Filter
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Gluing.ExteriorIso

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorTransfer

section Reverse

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) {τ : Parameter} (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
  (g : complexFibreOpenSmoothLineZeroSubmodule (spinLineAtlas P) ⊤)

/-- The inner radius `m₁ = (ρ₁ + m)/2`. -/
def revM₁ (ρ₁ ρ₂ : ℝ) : ℝ := (ρ₁ + (ρ₁ + ρ₂) / 2) / 2

/-- The outer radius `m₂ = (m + ρ₂)/2`. -/
def revM₂ (ρ₁ ρ₂ : ℝ) : ℝ := ((ρ₁ + ρ₂) / 2 + ρ₂) / 2

include h₁ h₁₂ h₂ in
theorem rev_radii : 4 * ‖τ.value‖ < ρ₁ ∧ ρ₁ < revM₁ ρ₁ ρ₂ ∧ revM₁ ρ₁ ρ₂ < (ρ₁ + ρ₂) / 2 ∧
    (ρ₁ + ρ₂) / 2 < revM₂ ρ₁ ρ₂ ∧ revM₂ ρ₁ ρ₂ < ρ₂ ∧ ρ₂ < 1 / 4 ∧ 0 < ‖τ.value‖ := by
  have := norm_pos_iff.mpr τ.nonzero
  unfold revM₁ revM₂
  refine ⟨h₁, by linarith, by linarith, by linarith, by linarith, h₂, this⟩

/-- The neck partition `λ₁` (`λ₂ = 1 − λ₁`). -/
def revCut (ρ₁ ρ₂ : ℝ) (z : ℂ) : ℝ := radialCut (revM₁ ρ₁ ρ₂) (revM₂ ρ₁ ρ₂) z

include h₁ h₁₂ h₂ in
theorem revCut_zero {z : ℂ} (hz : ‖z‖ ≤ revM₁ ρ₁ ρ₂) : revCut ρ₁ ρ₂ z = 0 := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := rev_radii h₁ h₁₂ h₂
  exact radialCut_zero (by linarith) (by linarith) hz

include h₁ h₁₂ h₂ in
theorem revCut_one {z : ℂ} (hz : revM₂ ρ₁ ρ₂ ≤ ‖z‖) : revCut ρ₁ ρ₂ z = 1 := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := rev_radii h₁ h₁₂ h₂
  exact radialCut_one (by linarith) (by linarith) hz

/-- The base coefficient. -/
abbrev bc (c : S.ι) (z : ℂ) : ℂ := complexFibreOriginalLineCoefficient (spinLineAtlas P) g c z

/-- **The reverse chart family** on the plumbing fibre. -/
def revFam (ρ₁ ρ₂ : ℝ) : S.ι ⊕ Unit → ℂ → ℂ
  | Sum.inl c => bc S P g c
  | Sum.inr _ => fun z => (revCut ρ₁ ρ₂ z : ℂ) * bc S P g e₁ z +
      ((1 - revCut ρ₁ ρ₂ z : ℝ) : ℂ) * (τ.value / (z * neckSpinRoot τ) * bc S P g e₂ (τ.value / z))

include h₁ h₁₂ h₂ in
theorem revFam_inr_first {z : ℂ} (hz : revM₂ ρ₁ ρ₂ ≤ ‖z‖) :
    revFam (τ := τ) S P e₁ e₂ g ρ₁ ρ₂ (Sum.inr ()) z = bc S P g e₁ z := by
  simp only [revFam, revCut_one h₁ h₁₂ h₂ hz, sub_self]
  simp

include h₁ h₁₂ h₂ in
theorem revFam_inr_second {z : ℂ} (hz : ‖z‖ ≤ revM₁ ρ₁ ρ₂) :
    revFam (τ := τ) S P e₁ e₂ g ρ₁ ρ₂ (Sum.inr ()) z =
      τ.value / (z * neckSpinRoot τ) * bc S P g e₂ (τ.value / z) := by
  simp only [revFam, revCut_zero h₁ h₁₂ h₂ hz, sub_zero]
  simp

/-! ### Smoothness -/

include he₁ in
theorem ball_sub_first_target : Metric.ball (0 : ℂ) 1 ⊆ (S.chart e₁).target := by
  rw [he₁]; exact Metric.ball_subset_closedBall.trans B.first_disk

include he₂ in
theorem ball_sub_second_target : Metric.ball (0 : ℂ) 1 ⊆ (S.chart e₂).target := by
  rw [he₂]; exact Metric.ball_subset_closedBall.trans B.second_disk

include he₁ he₂ in
theorem revFam_smooth :
    FamSmooth (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (revFam (τ := τ) S P e₁ e₂ g ρ₁ ρ₂) := by
  rintro (c | u)
  · change ContDiffOn ℝ ∞ (bc S P g c) (differentialChart B τ S (Sum.inl c)).target
    exact (coeff_contDiffOn g c).mono fun z hz => ((inl_target_iff B τ S c z).1 hz).1
  · change ContDiffOn ℝ ∞ _ (differentialChart B τ S (Sum.inr ())).target
    rw [inr_target]
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    have hz0 : z ≠ 0 := Plumbing.neck_ne_zero τ ⟨z, hz⟩
    have hb1 : z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz.2
    have h1 : ContDiffAt ℝ ∞ (bc S P g e₁) z :=
      (coeff_contDiffOn g e₁).contDiffAt ((S.chart e₁).open_target.mem_nhds
        (ball_sub_first_target B S e₁ he₁ hb1))
    have hw : τ.value / z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa using inverse_coordinate_lt_one τ ⟨z, hz⟩
    have h2 : ContDiffAt ℝ ∞ (bc S P g e₂) (τ.value / z) :=
      (coeff_contDiffOn g e₂).contDiffAt ((S.chart e₂).open_target.mem_nhds
        (ball_sub_second_target B S e₂ he₂ hw))
    have hinv : ContDiffAt ℝ ∞ (fun w : ℂ => w⁻¹) z := (contDiffAt_inv ℂ hz0).restrict_scalars ℝ
    have hd : ContDiffAt ℝ ∞ (fun w : ℂ => τ.value / w) z := by
      simpa [div_eq_mul_inv] using (contDiffAt_const (c := τ.value)).mul hinv
    have hroot : ContDiffAt ℝ ∞ (fun w : ℂ => τ.value / (w * neckSpinRoot τ)) z := by
      have hinv' : ContDiffAt ℝ ∞ (fun w : ℂ => (w * neckSpinRoot τ)⁻¹) z :=
        ((contDiffAt_inv ℂ (mul_ne_zero hz0 (neckSpinRoot_ne_zero τ))).restrict_scalars ℝ).comp z
          (contDiffAt_id.mul contDiffAt_const)
      simpa [div_eq_mul_inv] using (contDiffAt_const (c := τ.value)).mul hinv'
    have hc : ContDiff ℝ ∞ (fun w : ℂ => (revCut ρ₁ ρ₂ w : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (radialCut_contDiff _ _)
    have hc2 : ContDiff ℝ ∞ (fun w : ℂ => ((1 - revCut ρ₁ ρ₂ w : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (radialCut_contDiff _ _))
    exact (hc.contDiffAt.mul h1).add (hc2.contDiffAt.mul (hroot.mul (h2.comp z hd)))

/-! ### Descent -/

theorem ext_in_neck_cases (x : B.exterior)
    (h : exteriorInclusion B τ x ∈ (differentialChart B τ S (Sum.inr ())).source) :
    ((x : X) ∈ B.first.source ∧ ‖B.first x‖ < 1) ∨ ((x : X) ∈ B.second.source ∧ ‖B.second x‖ < 1) := by
  obtain ⟨z, -, hz⟩ : exteriorInclusion B τ x ∈ neckInclusion B τ '' univ := h
  rcases (neck_eq_ext_iff B τ z x).1 hz.symm with hb | hb
  · have hzt : (z : ℂ) ∈ B.first.target :=
      B.first_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using z.2.2.le)
    left
    refine ⟨by rw [hb]; exact B.first.map_target hzt, ?_⟩
    rw [hb, B.first.right_inv hzt]; exact z.2.2
  · have hw1 := inverse_coordinate_lt_one τ z
    have hzt : τ.value / (z : ℂ) ∈ B.second.target :=
      B.second_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using hw1.le)
    right
    refine ⟨by rw [hb]; exact B.second.map_target hzt, ?_⟩
    rw [hb, B.second.right_inv hzt]; exact hw1

include he₁ in
theorem chart_e₁_eq (x : X) : S.chart e₁ x = B.first x := by rw [he₁]

include he₂ in
theorem chart_e₂_eq (x : X) : S.chart e₂ x = B.second x := by rw [he₂]

theorem base_descent_val (c d : S.ι) {z : ℂ} (hz : z ∈ (S.chart c).target)
    (hd : (S.chart c).symm z ∈ (S.chart d).source) :
    bc S P g c z = P.change d c ((S.chart c).symm z) * bc S P g d (S.chart d ((S.chart c).symm z)) := by
  have h := coeff_descent g c d z ⟨hz, hd⟩
  rw [show complexFibreLineFrameCoefficient (spinLineAtlas P) c d z =
    P.change d c ((S.chart c).symm z) from spinLineCoeff_of_mem P c d ⟨hz, hd⟩] at h
  exact h

include he₁ he₂ h₁ h₁₂ h₂ in
theorem revFam_descent :
    FamDescent (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (revFam (τ := τ) S P e₁ e₂ g ρ₁ ρ₂) := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := rev_radii h₁ h₁₂ h₂
  intro i j z hz
  have hz' : z ∈ (transition (differentialChart B τ S) i j).source := hz
  have hcoef : complexFibreLineFrameCoefficient (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      i j z = plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ j i ((differentialChart B τ S i).symm z) :=
    spinLineCoeff_of_mem (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) i j hz'
  rw [hcoef]
  change revFam S P e₁ e₂ g ρ₁ ρ₂ i z = _ * revFam S P e₁ e₂ g ρ₁ ρ₂ j
    (differentialChart B τ S j ((differentialChart B τ S i).symm z))
  rcases i with c | u <;> rcases j with d | v
  · obtain ⟨hzc, hx⟩ := (inl_target_iff B τ S c z).1 hz'.1
    have hd : ((⟨_, hx⟩ : B.exterior) : X) ∈ (S.chart d).source := by
      have h2 : (differentialChart B τ S (Sum.inl c)).symm z ∈
        (differentialChart B τ S (Sum.inl d)).source := hz'.2
      rw [inl_symm B τ S c hzc hx] at h2
      exact (inl_source_iff B τ S d _).1 h2
    rw [inl_symm B τ S c hzc hx, inl_apply,
      plumbingSpinChange_exterior B τ S P e₁ e₂ he₁ he₂ d c ⟨_, hx⟩ ⟨hd, (S.chart c).map_target hzc⟩]
    exact base_descent_val S P g c d hzc hd
  · cases v
    obtain ⟨hzc, hx⟩ := (inl_target_iff B τ S c z).1 hz'.1
    have hn : exteriorInclusion B τ ⟨_, hx⟩ ∈ (differentialChart B τ S (Sum.inr ())).source := by
      have h2 : (differentialChart B τ S (Sum.inl c)).symm z ∈
        (differentialChart B τ S (Sum.inr ())).source := hz'.2
      rwa [inl_symm B τ S c hzc hx] at h2
    have hxc := (S.chart c).map_target hzc
    rw [inl_symm B τ S c hzc hx]
    rcases ext_in_neck_cases B S ⟨_, hx⟩ hn with ⟨hf, h1⟩ | ⟨hf, h1⟩
    · rw [fibChange_inr_first B τ S P e₁ e₂ he₁ he₂ c ⟨_, hx⟩ hxc hf h1,
        ext_eq_neck_first B τ ⟨_, hx⟩ hf h1, inr_apply]
      have hq := B.exterior_norm_first ⟨_, hx⟩ hf
      rw [revFam_inr_first S P e₁ e₂ h₁ h₁₂ h₂ g (by linarith)]
      have := base_descent_val S P g c e₁ hzc (by rw [he₁]; exact hf)
      rwa [chart_e₁_eq B S e₁ he₁] at this
    · rw [fibChange_inr_second B τ S P e₁ e₂ he₁ he₂ c ⟨_, hx⟩ hxc hf h1,
        ext_eq_neck_second B τ ⟨_, hx⟩ hf h1, inr_apply]
      have hq := B.exterior_norm_second ⟨_, hx⟩ hf
      have hw0 := second_ne_zero B ⟨_, hx⟩ hf
      have hsmall : ‖τ.value / B.second ((S.chart c).symm z)‖ ≤ revM₁ ρ₁ ρ₂ := by
        rw [norm_div]
        have hpos : 0 < ‖B.second ((S.chart c).symm z)‖ := by linarith
        rw [div_le_iff₀ hpos]
        nlinarith
      rw [revFam_inr_second S P e₁ e₂ h₁ h₁₂ h₂ g hsmall, div_div_cancel₀ τ.nonzero]
      have := base_descent_val S P g c e₂ hzc (by rw [he₂]; exact hf)
      rw [chart_e₂_eq B S e₂ he₂] at this
      change bc S P g c z = _
      rw [this]
      have hr := neckSpinRoot_ne_zero τ
      field_simp
      rw [mul_div_assoc, div_self τ.nonzero, mul_one]
  · cases u
    have hzn : z ∈ τ.neck := by
      have h0 : z ∈ (differentialChart B τ S (Sum.inr ())).target := hz'.1
      rwa [inr_target] at h0
    have h2 : (differentialChart B τ S (Sum.inr ())).symm z ∈
      (differentialChart B τ S (Sum.inl d)).source := hz'.2
    rw [inr_symm B τ S hzn] at h2
    obtain ⟨x, -, hxeq⟩ := h2
    have hxd : (x : X) ∈ (S.chart d).source := by
      apply (inl_source_iff B τ S d x).1
      rw [hxeq]
      have h3 : (differentialChart B τ S (Sum.inr ())).symm z ∈
        (differentialChart B τ S (Sum.inl d)).source := hz'.2
      rwa [inr_symm B τ S hzn] at h3
    rw [inr_symm B τ S hzn, ← hxeq, inl_apply]
    have hzt : z ∈ B.first.target :=
      B.first_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using hzn.2.le)
    have hw1 := inverse_coordinate_lt_one τ ⟨z, hzn⟩
    have hwt : τ.value / z ∈ B.second.target :=
      B.second_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using hw1.le)
    rcases (neck_eq_ext_iff B τ ⟨z, hzn⟩ x).1 hxeq with hb | hb
    · have hf : (x : X) ∈ B.first.source := by rw [hb]; exact B.first.map_target hzt
      have hu : B.first x = z := by rw [hb, B.first.right_inv hzt]
      have h1 : ‖B.first x‖ < 1 := by rw [hu]; exact hzn.2
      rw [plumbingSpinChange_neck B τ S P e₁ e₂ he₁ he₂ d x
        (Or.inl (firstBranch_mem_source B τ x hf h1)),
        spinClutching_first B τ S P e₁ e₂ d x (firstBranch_mem_source B τ x hf h1)]
      have hq := B.exterior_norm_first x hf
      rw [hu] at hq
      change revFam S P e₁ e₂ g ρ₁ ρ₂ (Sum.inr ()) z = _
      rw [revFam_inr_first S P e₁ e₂ h₁ h₁₂ h₂ g (by linarith)]
      have hzt' : z ∈ (S.chart e₁).target := by rw [he₁]; exact hzt
      have hsx : (S.chart e₁).symm z = x := by rw [he₁, hb]
      have := base_descent_val S P g e₁ d hzt' (by rw [hsx]; exact hxd)
      rwa [hsx] at this
    · have hf : (x : X) ∈ B.second.source := by rw [hb]; exact B.second.map_target hwt
      have hu : B.second x = τ.value / z := by rw [hb, B.second.right_inv hwt]
      have h1 : ‖B.second x‖ < 1 := by rw [hu]; exact hw1
      rw [plumbingSpinChange_neck B τ S P e₁ e₂ he₁ he₂ d x
        (Or.inr (secondBranch_mem_source B τ x hf h1)),
        spinClutching_second B τ S P e₁ e₂ d x (secondBranch_mem_source B τ x hf h1)]
      have hq := B.exterior_norm_second x hf
      rw [hu] at hq
      have hz0 : z ≠ 0 := Plumbing.neck_ne_zero τ ⟨z, hzn⟩
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hsmall : ‖z‖ ≤ revM₁ ρ₁ ρ₂ := by
        rw [norm_div, lt_div_iff₀ hzpos] at hq
        nlinarith
      change revFam S P e₁ e₂ g ρ₁ ρ₂ (Sum.inr ()) z = _
      rw [revFam_inr_second S P e₁ e₂ h₁ h₁₂ h₂ g hsmall]
      have hwt' : τ.value / z ∈ (S.chart e₂).target := by rw [he₂]; exact hwt
      have hsx : (S.chart e₂).symm (τ.value / z) = x := by rw [he₂, hb]
      have := base_descent_val S P g e₂ d hwt' (by rw [hsx]; exact hxd)
      rw [hsx] at this
      rw [this, hu]
      have hr := neckSpinRoot_ne_zero τ
      field_simp
      rfl
  · cases u; cases v
    have hzn : z ∈ τ.neck := by
      have h0 : z ∈ (differentialChart B τ S (Sum.inr ())).target := hz'.1
      rwa [inr_target] at h0
    rw [inr_symm B τ S hzn, inr_apply,
      plumbingSpinChange_self B τ S P e₁ e₂ he₁ he₂ _ _ (inr_source B τ S _), one_mul]

/-- **The reverse transfer** of a smooth base section. -/
def revSection : complexFibreOpenSmoothLineZeroSubmodule
    (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤ :=
  mkSection (revFam (τ := τ) S P e₁ e₂ g ρ₁ ρ₂)
    (revFam_smooth B S P e₁ e₂ he₁ he₂ hcharts g)
    (revFam_descent B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ g)

theorem coeff_revSection (i : S.ι ⊕ Unit) {z : ℂ}
    (hz : z ∈ (differentialChart B τ S i).target) :
    complexFibreOriginalLineCoefficient (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
        (revSection B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂ g) i z =
      revFam (τ := τ) S P e₁ e₂ g ρ₁ ρ₂ i z := by
  unfold revSection
  exact coeff_mkSection (𝔛 := plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) _ _ _ i hz

end Reverse

end ArithCoh.Jorgenson.Gluing.ExteriorTransfer
