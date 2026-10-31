module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AreaGreen

/-!
# The area identity on the plumbed genus-2 fibre, in planar form (exterior part)

For planar forms `ω, η` (`PlanarForm τ`) and a primitive `F` of `ω.f` on the cut cover, put
`Ψ = conj F · η.f`. With a bump cut-off `smoothW` vanishing near the two holes, Green's theorem
on the fundamental rectangle and on the two closed squares around the holes gives
(`exterior_green`)

  `rectBdry Ψ (outer) − rectBdry Ψ (square 1) − rectBdry Ψ (square 2)
     = 2i ∫_{ERc} conj (ω.f) · η.f`,

where `ERc` is the closed fundamental rectangle minus the two closed squares; and the outer
boundary integral is `conj A₁(ω) B₁(η) − conj B₁(ω) A₁(η)` (`rectBdry_outer_conj`, from the jump
relations of `F`).
-/

@[expose] public noncomputable section

open Set Topology Filter Complex Metric MeasureTheory intervalIntegral
open scoped Interval ComplexConjugate

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero.Stokes

/-! ### Regions -/

/-- The closed fundamental rectangle. -/
abbrev fRect : Set ℂ := Icc (1 / 4 : ℝ) (5 / 4) ×ℂ Icc (1 / 4 : ℝ) (5 / 4)
/-- The closed square around the first hole. -/
abbrev cSq1 : Set ℂ := Icc (122 / 256 : ℝ) (134 / 256) ×ℂ Icc (186 / 256 : ℝ) (198 / 256)
/-- The closed square around the second hole. -/
abbrev cSq2 : Set ℂ := Icc (250 / 256 : ℝ) (262 / 256) ×ℂ Icc (186 / 256 : ℝ) (198 / 256)
/-- The closed square `[-3/8, 3/8]²` (the squares around the holes in the neck coordinates). -/
abbrev cSqZ : Set ℂ := Icc (-3 / 8 : ℝ) (3 / 8) ×ℂ Icc (-3 / 8 : ℝ) (3 / 8)

/-- The exterior region: the closed fundamental rectangle minus the two closed squares. -/
def ERc : Set ℂ := fRect \ (cSq1 ∪ cSq2)

theorem measurableSet_rect (a b c d : ℝ) : MeasurableSet (Icc a b ×ℂ Icc c d) :=
  (measurable_re measurableSet_Icc).inter (measurable_im measurableSet_Icc)

theorem measurableSet_ERc : MeasurableSet ERc :=
  (measurableSet_rect _ _ _ _).diff ((measurableSet_rect _ _ _ _).union (measurableSet_rect _ _ _ _))

theorem isCompact_fRect : IsCompact fRect := isCompact_rect _ _ _ _

/-! ### Distances -/

theorem le_dist_of_re {W p : ℂ} {r : ℝ} (h : r ≤ |W.re - p.re|) : r ≤ dist W p := by
  rw [dist_eq_norm]; exact h.trans (re_le_norm_sub W p)

theorem le_dist_of_im {W p : ℂ} {r : ℝ} (h : r ≤ |W.im - p.im|) : r ≤ dist W p := by
  rw [dist_eq_norm]; exact h.trans (im_le_norm_sub W p)

theorem lt_norm_of_not_mem_sq {W p : ℂ} {a : ℝ}
    (h : W ∉ Icc (p.re - a) (p.re + a) ×ℂ Icc (p.im - a) (p.im + a)) : a < ‖W - p‖ := by
  rw [mem_reProdIm, mem_Icc, mem_Icc] at h
  by_cases h1 : p.re - a ≤ W.re ∧ W.re ≤ p.re + a
  · have h2 : ¬ (p.im - a ≤ W.im ∧ W.im ≤ p.im + a) := fun h2 => h ⟨h1, h2⟩
    refine lt_of_lt_of_le ?_ (im_le_norm_sub W p)
    rw [lt_abs]
    by_contra hc
    push_neg at hc
    exact h2 ⟨by linarith [hc.2], by linarith [hc.1]⟩
  · refine lt_of_lt_of_le ?_ (re_le_norm_sub W p)
    rw [lt_abs]
    by_contra hc
    push_neg at hc
    exact h1 ⟨by linarith [hc.2], by linarith [hc.1]⟩

theorem cSq1_eq : cSq1 = Icc (Pt1.re - 6 / 256) (Pt1.re + 6 / 256) ×ℂ
    Icc (Pt1.im - 6 / 256) (Pt1.im + 6 / 256) := by
  simp only [Pt1_re, Pt1_im]; norm_num [cSq1]

theorem cSq2_eq : cSq2 = Icc (Pt2.re - 6 / 256) (Pt2.re + 6 / 256) ×ℂ
    Icc (Pt2.im - 6 / 256) (Pt2.im + 6 / 256) := by
  simp only [Pt2_re, Pt2_im]; norm_num [cSq2]

theorem lt_norm_of_not_cSq1 {W : ℂ} (h : W ∉ cSq1) : 6 / 256 < ‖W - Pt1‖ :=
  lt_norm_of_not_mem_sq (by rwa [← cSq1_eq])

theorem lt_norm_of_not_cSq2 {W : ℂ} (h : W ∉ cSq2) : 6 / 256 < ‖W - Pt2‖ :=
  lt_norm_of_not_mem_sq (by rwa [← cSq2_eq])

theorem norm_sub_lt_of_mem_sq {W p : ℂ} {a : ℝ}
    (h : W ∈ Icc (p.re - a) (p.re + a) ×ℂ Icc (p.im - a) (p.im + a)) : ‖W - p‖ ≤ 2 * a := by
  rw [mem_reProdIm, mem_Icc, mem_Icc] at h
  refine (norm_sub_le_re_im W p).trans ?_
  have h1 : |W.re - p.re| ≤ a := abs_le.mpr ⟨by linarith [h.1.1], by linarith [h.1.2]⟩
  have h2 : |W.im - p.im| ≤ a := abs_le.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
  linarith

theorem norm_le_of_cSq1 {W : ℂ} (h : W ∈ cSq1) : ‖W - Pt1‖ ≤ 12 / 256 := by
  have := norm_sub_lt_of_mem_sq (by rwa [← cSq1_eq])
  linarith

theorem norm_le_of_cSq2 {W : ℂ} (h : W ∈ cSq2) : ‖W - Pt2‖ ≤ 12 / 256 := by
  have := norm_sub_lt_of_mem_sq (by rwa [← cSq2_eq])
  linarith

theorem dist_Pt2_of_near_Pt1 {W : ℂ} (h : ‖W - Pt1‖ ≤ 1 / 16) : 1 / 4 ≤ dist W Pt2 := by
  have h1 := (re_le_norm_sub W Pt1).trans h
  rw [abs_le] at h1
  apply le_dist_of_re
  simp only [Pt1_re, Pt2_re] at h1 ⊢
  rw [abs_sub_comm, abs_of_pos (by linarith)]
  linarith

theorem dist_Pt1_of_near_Pt2 {W : ℂ} (h : ‖W - Pt2‖ ≤ 1 / 16) : 1 / 4 ≤ dist W Pt1 := by
  have h1 := (re_le_norm_sub W Pt2).trans h
  rw [abs_le] at h1
  apply le_dist_of_re
  simp only [Pt1_re, Pt2_re] at h1 ⊢
  rw [abs_of_pos (by linarith)]
  linarith

/-- The closed squares minus the holes lie in the overlap annuli. -/
theorem mem_An1_of {W : ℂ} (h : W ∈ cSq1) (h' : 1 / 64 < ‖W - Pt1‖) : W ∈ An1 :=
  ⟨h', by linarith [norm_le_of_cSq1 h]⟩

theorem mem_An2_of {W : ℂ} (h : W ∈ cSq2) (h' : 1 / 64 < ‖W - Pt2‖) : W ∈ An2 :=
  ⟨h', by linarith [norm_le_of_cSq2 h]⟩

theorem An1_subset_Ucov : An1 ⊆ Ucov := fun _ hW => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hW))))
theorem An2_subset_Ucov : An2 ⊆ Ucov := fun _ hW => Or.inl (Or.inl (Or.inr hW))

theorem mem_fRect {W : ℂ} : W ∈ fRect ↔ (1 / 4 ≤ W.re ∧ W.re ≤ 5 / 4) ∧
    (1 / 4 ≤ W.im ∧ W.im ≤ 5 / 4) := by
  rw [mem_reProdIm, mem_Icc, mem_Icc]

theorem cSq1_subset_fRect : cSq1 ⊆ fRect := by
  intro W hW
  rw [mem_reProdIm, mem_Icc, mem_Icc] at hW
  rw [mem_fRect]
  exact ⟨⟨by linarith [hW.1.1], by linarith [hW.1.2]⟩, ⟨by linarith [hW.2.1], by linarith [hW.2.2]⟩⟩

theorem cSq2_subset_fRect : cSq2 ⊆ fRect := by
  intro W hW
  rw [mem_reProdIm, mem_Icc, mem_Icc] at hW
  rw [mem_fRect]
  exact ⟨⟨by linarith [hW.1.1], by linarith [hW.1.2]⟩, ⟨by linarith [hW.2.1], by linarith [hW.2.2]⟩⟩

theorem Sq1_subset_cSq1 : Sq1 ⊆ cSq1 := by
  intro W hW
  rw [mem_orect] at hW
  rw [mem_reProdIm, mem_Icc, mem_Icc]
  exact ⟨⟨hW.1.le, hW.2.1.le⟩, ⟨hW.2.2.1.le, hW.2.2.2.le⟩⟩

theorem Sq2_subset_cSq2 : Sq2 ⊆ cSq2 := by
  intro W hW
  rw [mem_orect] at hW
  rw [mem_reProdIm, mem_Icc, mem_Icc]
  exact ⟨⟨hW.1.le, hW.2.1.le⟩, ⟨hW.2.2.1.le, hW.2.2.2.le⟩⟩

theorem ERc_subset_Ucov : ERc ⊆ Ucov := by
  intro W hW
  obtain ⟨h1, h2⟩ := hW
  rw [mem_fRect] at h1
  exact mem_Ucov_of h1.1.1 h1.1.2 h1.2.1 h1.2.2 (fun h => h2 (Or.inl (Sq1_subset_cSq1 h)))
    (fun h => h2 (Or.inr (Sq2_subset_cSq2 h)))

/-! ### The cut-off near the holes -/

/-- The bump at the first hole (`= 1` on `|W - p₁| ≤ 1/60`, `= 0` for `|W - p₁| ≥ 1/50`). -/
def bW1 : ContDiffBump Pt1 := ⟨1 / 60, 1 / 50, by norm_num, by norm_num⟩
/-- The bump at the second hole. -/
def bW2 : ContDiffBump Pt2 := ⟨1 / 60, 1 / 50, by norm_num, by norm_num⟩

/-- The open set on which the cut-off function is smooth. -/
def UW : Set ℂ := Ucov ∪ ball Pt1 (1 / 60) ∪ ball Pt2 (1 / 60)

theorem isOpen_UW : IsOpen UW := (isOpen_Ucov.union isOpen_ball).union isOpen_ball

theorem fRect_subset_UW : fRect ⊆ UW := by
  intro W hW
  by_cases h1 : W ∈ Sq1
  · by_cases h1' : 1 / 64 < ‖W - Pt1‖
    · exact Or.inl (Or.inl (An1_subset_Ucov (mem_An1_of (Sq1_subset_cSq1 h1) h1')))
    · refine Or.inl (Or.inr ?_)
      rw [mem_ball, dist_eq_norm]; push_neg at h1'; linarith
  by_cases h2 : W ∈ Sq2
  · by_cases h2' : 1 / 64 < ‖W - Pt2‖
    · exact Or.inl (Or.inl (An2_subset_Ucov (mem_An2_of (Sq2_subset_cSq2 h2) h2')))
    · refine Or.inr ?_
      rw [mem_ball, dist_eq_norm]; push_neg at h2'; linarith
  rw [mem_fRect] at hW
  exact Or.inl (Or.inl (mem_Ucov_of hW.1.1 hW.1.2 hW.2.1 hW.2.2 h1 h2))

open scoped Classical in
/-- `Ψ` cut off near the two holes and extended by zero. -/
def smoothW (Ψ : ℂ → ℂ) (W : ℂ) : ℂ :=
  if W ∈ Ucov then ((1 - bW1 W - bW2 W : ℝ) : ℂ) * Ψ W else 0

theorem cut_eq_zero_of_ball {W : ℂ} (h : W ∈ ball Pt1 (1 / 60) ∪ ball Pt2 (1 / 60)) :
    1 - bW1 W - bW2 W = 0 := by
  rcases h with h | h
  · have hn : ‖W - Pt1‖ ≤ 1 / 16 := by rw [mem_ball, dist_eq_norm] at h; linarith
    rw [bW1.one_of_mem_closedBall (ball_subset_closedBall h),
      bW2.zero_of_le_dist (le_trans (by norm_num [bW2]) (dist_Pt2_of_near_Pt1 hn))]
    ring
  · have hn : ‖W - Pt2‖ ≤ 1 / 16 := by rw [mem_ball, dist_eq_norm] at h; linarith
    rw [bW2.one_of_mem_closedBall (ball_subset_closedBall h),
      bW1.zero_of_le_dist (le_trans (by norm_num [bW1]) (dist_Pt1_of_near_Pt2 hn))]
    ring

theorem smoothW_eq_zero {Ψ : ℂ → ℂ} {W : ℂ} (h : W ∈ ball Pt1 (1 / 60) ∪ ball Pt2 (1 / 60)) :
    smoothW Ψ W = 0 := by
  unfold smoothW
  split_ifs
  · rw [cut_eq_zero_of_ball h]; simp
  · rfl

theorem smoothW_eq_of_far {Ψ : ℂ → ℂ} {W : ℂ} (hW : W ∈ Ucov) (h1 : 1 / 50 ≤ dist W Pt1)
    (h2 : 1 / 50 ≤ dist W Pt2) : smoothW Ψ W = Ψ W := by
  unfold smoothW
  rw [if_pos hW, bW1.zero_of_le_dist (by simpa [bW1] using h1),
    bW2.zero_of_le_dist (by simpa [bW2] using h2)]
  simp

theorem contDiff_cut : ContDiff ℝ 1 (fun W : ℂ => ((1 - bW1 W - bW2 W : ℝ) : ℂ)) :=
  ofRealCLM.contDiff.comp ((contDiff_const.sub bW1.contDiff).sub bW2.contDiff)

theorem contDiffOn_smoothW {Ψ : ℂ → ℂ} (hΨ : ContDiffOn ℝ 1 Ψ Ucov) :
    ContDiffOn ℝ 1 (smoothW Ψ) UW := by
  intro W hW
  apply ContDiffAt.contDiffWithinAt
  by_cases hU : W ∈ Ucov
  · have he : smoothW Ψ =ᶠ[𝓝 W] fun W => ((1 - bW1 W - bW2 W : ℝ) : ℂ) * Ψ W := by
      filter_upwards [isOpen_Ucov.mem_nhds hU] with W' hW'
      rw [smoothW, if_pos hW']
    exact (contDiff_cut.contDiffAt.mul ((hΨ W hU).contDiffAt (isOpen_Ucov.mem_nhds hU))).congr_of_eventuallyEq he
  · have hb : W ∈ ball Pt1 (1 / 60) ∪ ball Pt2 (1 / 60) := by
      rcases hW with (h | h) | h
      · exact absurd h hU
      · exact Or.inl h
      · exact Or.inr h
    have ho : IsOpen (ball Pt1 (1 / 60) ∪ ball Pt2 (1 / 60)) := isOpen_ball.union isOpen_ball
    have he : smoothW Ψ =ᶠ[𝓝 W] fun _ => 0 := by
      filter_upwards [ho.mem_nhds hb] with W' hW'
      exact smoothW_eq_zero hW'
    exact contDiffAt_const.congr_of_eventuallyEq he

/-! ### Smoothness of `conj F · G` -/

theorem contDiffOn_conj_mul {F G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (hG : DifferentiableOn ℂ G U) :
    ContDiffOn ℝ 1 (fun w => conj (F w) * G w) U := by
  have hF' : ContDiffOn ℝ 1 F U := ((hF.contDiffOn hU).restrict_scalars ℝ)
  have hG' : ContDiffOn ℝ 1 G U := ((hG.contDiffOn hU).restrict_scalars ℝ)
  exact (conjCLE.contDiff.comp_contDiffOn hF').mul hG'

/-! ### The outer boundary -/

section Outer

variable {τ : ℂ} (ω η : PlanarForm τ) {F : ℂ → ℂ} (hF : ∀ W ∈ Ucov, HasDerivAt F (ω.f W) W)

include hF in
/-- **The outer boundary integral of `conj F · η`** is `conj A₁(ω) B₁(η) − conj B₁(ω) A₁(η)`. -/
theorem rectBdry_outer_conj :
    rectBdry (fun W => conj (F W) * η.f W) (1 / 4) (5 / 4) (1 / 4) (5 / 4) =
      conj ω.A1 * η.B1 - conj ω.B1 * η.A1 := by
  have hFc : ContinuousOn (fun W => conj (F W)) Ucov := fun W hW =>
    (continuous_conj.continuousAt.comp (hF W hW).continuousAt).continuousWithinAt
  have hgc : ContinuousOn η.f Ucov := η.hf.continuousOn.mono Ucov_subset_Dom
  have hFg : ContinuousOn (fun W => conj (F W) * η.f W) Ucov := hFc.mul hgc
  have iFb : IntervalIntegrable (fun x : ℝ => conj (F (x + ((1 / 4 : ℝ) : ℂ) * I)) *
      η.f (x + ((1 / 4 : ℝ) : ℂ) * I)) MeasureTheory.volume (1 / 4) (5 / 4) :=
    (continuousOn_horiz hFg fun x hx => bot_mem (uIcc_full ▸ hx)).intervalIntegrable
  have igb : IntervalIntegrable (fun x : ℝ => η.f (x + ((1 / 4 : ℝ) : ℂ) * I))
      MeasureTheory.volume (1 / 4) (5 / 4) :=
    (continuousOn_horiz hgc fun x hx => bot_mem (uIcc_full ▸ hx)).intervalIntegrable
  have iFl : IntervalIntegrable (fun y : ℝ => conj (F (((1 / 4 : ℝ) : ℂ) + y * I)) *
      η.f (((1 / 4 : ℝ) : ℂ) + y * I)) MeasureTheory.volume (1 / 4) (5 / 4) :=
    (continuousOn_vert hFg fun y hy => left_mem (uIcc_full ▸ hy)).intervalIntegrable
  have igl : IntervalIntegrable (fun y : ℝ => η.f (((1 / 4 : ℝ) : ℂ) + y * I))
      MeasureTheory.volume (1 / 4) (5 / 4) :=
    (continuousOn_vert hgc fun y hy => left_mem (uIcc_full ▸ hy)).intervalIntegrable
  have hT : (∫ x : ℝ in (1 / 4 : ℝ)..(5 / 4), conj (F (x + ((5 / 4 : ℝ) : ℂ) * I)) *
      η.f (x + ((5 / 4 : ℝ) : ℂ) * I)) =
      (∫ x : ℝ in (1 / 4 : ℝ)..(5 / 4), conj (F (x + ((1 / 4 : ℝ) : ℂ) * I)) *
        η.f (x + ((1 / 4 : ℝ) : ℂ) * I)) + conj ω.B1 * η.A1 := by
    rw [PlanarForm.A1, ← intervalIntegral.integral_const_mul, ← integral_add iFb (igb.const_mul _)]
    refine integral_congr fun x hx => ?_
    have hx' := uIcc_full ▸ hx
    rw [jump_im ω hF hx', η.per_im x hx', map_add]
    ring
  have hR : (∫ y : ℝ in (1 / 4 : ℝ)..(5 / 4), conj (F (((5 / 4 : ℝ) : ℂ) + y * I)) *
      η.f (((5 / 4 : ℝ) : ℂ) + y * I)) =
      (∫ y : ℝ in (1 / 4 : ℝ)..(5 / 4), conj (F (((1 / 4 : ℝ) : ℂ) + y * I)) *
        η.f (((1 / 4 : ℝ) : ℂ) + y * I)) +
        conj ω.A1 * ∫ y : ℝ in (1 / 4 : ℝ)..(5 / 4), η.f (((1 / 4 : ℝ) : ℂ) + y * I) := by
    rw [← intervalIntegral.integral_const_mul, ← integral_add iFl (igl.const_mul _)]
    refine integral_congr fun y hy => ?_
    have hy' := uIcc_full ▸ hy
    rw [jump_re ω hF hy', η.per_re y hy', map_add]
    ring
  unfold rectBdry
  rw [hT, hR]
  simp only [PlanarForm.B1]
  ring

end Outer

/-! ### Green's theorem on the exterior region -/

section Exterior

variable {τ : ℂ} (ω η : PlanarForm τ) {F : ℂ → ℂ} (hF : ∀ W ∈ Ucov, HasDerivAt F (ω.f W) W)

/-- Points far from both holes. -/
def farSet : Set ℂ := {W | W ∈ Ucov ∧ 1 / 50 ≤ dist W Pt1 ∧ 1 / 50 ≤ dist W Pt2}

theorem bdryIn_outer : BdryIn farSet (1 / 4) (5 / 4) (1 / 4) (5 / 4) := by
  rw [BdryIn, uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 5 / 4)]
  have hd : ∀ (W : ℂ), (W.im = 1 / 4 ∨ W.im = 5 / 4 ∨ W.re = 1 / 4 ∨ W.re = 5 / 4) →
      1 / 50 ≤ dist W Pt1 ∧ 1 / 50 ≤ dist W Pt2 := by
    intro W hW
    rcases hW with h | h | h | h
    · exact ⟨le_dist_of_im (by rw [h]; norm_num), le_dist_of_im (by rw [h]; norm_num)⟩
    · exact ⟨le_dist_of_im (by rw [h]; norm_num), le_dist_of_im (by rw [h]; norm_num)⟩
    · exact ⟨le_dist_of_re (by rw [h]; norm_num), le_dist_of_re (by rw [h]; norm_num)⟩
    · exact ⟨le_dist_of_re (by rw [h]; norm_num), le_dist_of_re (by rw [h]; norm_num)⟩
  refine ⟨fun x hx => ⟨⟨?_, hd _ (Or.inl (by simp))⟩, ⟨?_, hd _ (Or.inr (Or.inl (by simp)))⟩⟩,
    fun y hy => ⟨⟨?_, hd _ (Or.inr (Or.inr (Or.inl (by simp))))⟩,
      ⟨?_, hd _ (Or.inr (Or.inr (Or.inr (by simp))))⟩⟩⟩
  · exact bot_mem hx
  · exact top_mem hx
  · exact left_mem hy
  · exact right_mem hy

/-- The edges of `[p.re - a, p.re + a] × [p.im - a, p.im + a]` lie in any set containing the
points of the square at distance `≥ a` from `p`. -/
theorem bdryIn_sq_gen {K : Set ℂ} {p : ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hK : ∀ W ∈ Icc (p.re - a) (p.re + a) ×ℂ Icc (p.im - a) (p.im + a), a ≤ ‖W - p‖ → W ∈ K) :
    BdryIn K (p.re - a) (p.re + a) (p.im - a) (p.im + a) := by
  have hmem : ∀ x y : ℝ, x ∈ Icc (p.re - a) (p.re + a) → y ∈ Icc (p.im - a) (p.im + a) →
      (x : ℂ) + y * I ∈ Icc (p.re - a) (p.re + a) ×ℂ Icc (p.im - a) (p.im + a) :=
    fun x y hx hy => by
      rw [mem_reProdIm]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      exact ⟨hx, hy⟩
  have hre : ∀ x y : ℝ, |x - p.re| = a → a ≤ ‖(x : ℂ) + y * I - p‖ := fun x y h => by
    refine le_trans ?_ (re_le_norm_sub _ p); simp [h]
  have him : ∀ x y : ℝ, |y - p.im| = a → a ≤ ‖(x : ℂ) + y * I - p‖ := fun x y h => by
    refine le_trans ?_ (im_le_norm_sub _ p); simp [h]
  have hx : p.re - a ≤ p.re + a := by linarith
  have hy : p.im - a ≤ p.im + a := by linarith
  have l0 : |p.re - a - p.re| = a := by
    rw [show p.re - a - p.re = -a by ring, abs_neg, abs_of_nonneg ha]
  have l1 : |p.re + a - p.re| = a := by rw [show p.re + a - p.re = a by ring, abs_of_nonneg ha]
  have m0 : |p.im - a - p.im| = a := by
    rw [show p.im - a - p.im = -a by ring, abs_neg, abs_of_nonneg ha]
  have m1 : |p.im + a - p.im| = a := by rw [show p.im + a - p.im = a by ring, abs_of_nonneg ha]
  rw [BdryIn, uIcc_of_le hx, uIcc_of_le hy]
  refine ⟨fun x hx' => ⟨hK _ (hmem x _ hx' ⟨le_rfl, hy⟩) (him x _ m0),
      hK _ (hmem x _ hx' ⟨hy, le_rfl⟩) (him x _ m1)⟩,
    fun y hy' => ⟨hK _ (hmem _ y ⟨le_rfl, hx⟩ hy') (hre _ y l0),
      hK _ (hmem _ y ⟨hx, le_rfl⟩ hy') (hre _ y l1)⟩⟩

theorem bdryIn_sq1 : BdryIn farSet (122 / 256) (134 / 256) (186 / 256) (198 / 256) := by
  have h := bdryIn_sq_gen (K := farSet) (p := Pt1) (a := 6 / 256) (by norm_num) (by
    intro W hW hn
    rw [← cSq1_eq] at hW
    refine ⟨An1_subset_Ucov (mem_An1_of hW (by linarith)), ?_, ?_⟩
    · rw [dist_eq_norm]; linarith
    · exact le_trans (by norm_num) (dist_Pt2_of_near_Pt1 (by linarith [norm_le_of_cSq1 hW])))
  simp only [Pt1_re, Pt1_im] at h
  norm_num at h ⊢
  exact h

theorem bdryIn_sq2 : BdryIn farSet (250 / 256) (262 / 256) (186 / 256) (198 / 256) := by
  have h := bdryIn_sq_gen (K := farSet) (p := Pt2) (a := 6 / 256) (by norm_num) (by
    intro W hW hn
    rw [← cSq2_eq] at hW
    refine ⟨An2_subset_Ucov (mem_An2_of hW (by linarith)), ?_, ?_⟩
    · exact le_trans (by norm_num) (dist_Pt1_of_near_Pt2 (by linarith [norm_le_of_cSq2 hW]))
    · rw [dist_eq_norm]; linarith)
  simp only [Pt2_re, Pt2_im] at h
  norm_num at h ⊢
  exact h

include hF in
/-- **Green's theorem on the exterior region.** -/
theorem exterior_green :
    rectBdry (fun W => conj (F W) * η.f W) (1 / 4) (5 / 4) (1 / 4) (5 / 4) -
      rectBdry (fun W => conj (F W) * η.f W) (122 / 256) (134 / 256) (186 / 256) (198 / 256) -
      rectBdry (fun W => conj (F W) * η.f W) (250 / 256) (262 / 256) (186 / 256) (198 / 256) =
      2 * I * ∫ W in ERc, conj (ω.f W) * η.f W := by
  set Ψ : ℂ → ℂ := fun W => conj (F W) * η.f W with hΨdef
  have hFd : DifferentiableOn ℂ F Ucov := fun W hW => (hF W hW).differentiableAt.differentiableWithinAt
  have hΨ : ContDiffOn ℝ 1 Ψ Ucov :=
    contDiffOn_conj_mul isOpen_Ucov hFd (η.hf.mono Ucov_subset_Dom)
  have hs := contDiffOn_smoothW hΨ
  have hfar : ∀ W ∈ farSet, smoothW Ψ W = Ψ W := fun W hW => smoothW_eq_of_far hW.1 hW.2.1 hW.2.2
  have g0 := rectBdry_eq_area isOpen_UW hs (by norm_num) (by norm_num) fRect_subset_UW
  have g1 := rectBdry_eq_area isOpen_UW hs (by norm_num) (by norm_num)
    (cSq1_subset_fRect.trans fRect_subset_UW)
  have g2 := rectBdry_eq_area isOpen_UW hs (by norm_num) (by norm_num)
    (cSq2_subset_fRect.trans fRect_subset_UW)
  rw [rectBdry_congr bdryIn_outer hfar] at g0
  rw [rectBdry_congr bdryIn_sq1 hfar] at g1
  rw [rectBdry_congr bdryIn_sq2 hfar] at g2
  rw [g0, g1, g2]
  -- splitting the rectangle
  have hint : IntegrableOn (fun z => lam (fderiv ℝ (smoothW Ψ) z)) fRect :=
    integrableOn_lam isOpen_UW hs isCompact_fRect fRect_subset_UW
  have hm1 : MeasurableSet cSq1 := measurableSet_rect _ _ _ _
  have hm2 : MeasurableSet cSq2 := measurableSet_rect _ _ _ _
  have hdisj12 : Disjoint cSq1 cSq2 := by
    rw [Set.disjoint_left]
    intro W h1 h2
    rw [mem_reProdIm, mem_Icc, mem_Icc] at h1 h2
    linarith [h1.1.2, h2.1.1]
  have hsplit : fRect = ERc ∪ (cSq1 ∪ cSq2) := by
    rw [ERc, diff_union_self, union_eq_left.mpr (union_subset cSq1_subset_fRect cSq2_subset_fRect)]
  have hpt : ∀ W ∈ ERc, lam (fderiv ℝ (smoothW Ψ) W) = 2 * I * (conj (ω.f W) * η.f W) := by
    intro W hW
    have hWU := ERc_subset_Ucov hW
    have hn1 : 6 / 256 < ‖W - Pt1‖ := lt_norm_of_not_cSq1 fun h => hW.2 (Or.inl h)
    have hn2 : 6 / 256 < ‖W - Pt2‖ := lt_norm_of_not_cSq2 fun h => hW.2 (Or.inr h)
    have hopen : IsOpen {W | W ∈ Ucov ∧ 1 / 50 < dist W Pt1 ∧ 1 / 50 < dist W Pt2} :=
      isOpen_Ucov.inter ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
        (isOpen_lt continuous_const (continuous_id.dist continuous_const)))
    have hev : smoothW Ψ =ᶠ[𝓝 W] Ψ := by
      filter_upwards [hopen.mem_nhds ⟨hWU, by rw [dist_eq_norm]; linarith,
        by rw [dist_eq_norm]; linarith⟩] with W' hW'
      exact smoothW_eq_of_far hW'.1 hW'.2.1.le hW'.2.2.le
    rw [hev.fderiv_eq]
    have hG : HasDerivAt η.f (deriv η.f W) W :=
      ((η.hf W (Ucov_subset_Dom hWU)).differentiableAt
        (isOpen_Dom.mem_nhds (Ucov_subset_Dom hWU))).hasDerivAt
    rw [hΨdef, lam_conj_mul (hF W hWU) hG]
    ring
  have hE : (∫ z in fRect, lam (fderiv ℝ (smoothW Ψ) z)) =
      (∫ z in ERc, lam (fderiv ℝ (smoothW Ψ) z)) + (∫ z in cSq1, lam (fderiv ℝ (smoothW Ψ) z)) +
        ∫ z in cSq2, lam (fderiv ℝ (smoothW Ψ) z) := by
    conv_lhs => rw [hsplit]
    rw [setIntegral_union (show Disjoint ERc (cSq1 ∪ cSq2) from disjoint_sdiff_left) (hm1.union hm2) (hint.mono_set diff_subset)
      (hint.mono_set (union_subset cSq1_subset_fRect cSq2_subset_fRect)),
      setIntegral_union hdisj12 hm2 (hint.mono_set cSq1_subset_fRect)
        (hint.mono_set cSq2_subset_fRect)]
    ring
  -- on the exterior region the cut-off is invisible
  have hERc : (∫ z in ERc, lam (fderiv ℝ (smoothW Ψ) z)) =
      2 * I * ∫ W in ERc, conj (ω.f W) * η.f W := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_ERc fun W hW => hpt W hW
  rw [hE, hERc]
  ring

end Exterior

end ArithCoh.Jorgenson.Degeneration.PairZero.Stokes
