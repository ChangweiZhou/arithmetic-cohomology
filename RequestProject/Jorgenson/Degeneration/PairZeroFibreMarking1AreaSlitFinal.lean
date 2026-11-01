module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AreaSlitMain

/-!
# The planar area identity without the core-period condition (real positive parameter)

**`planar_area_self`**: for `τ = s ∈ (0, 1/16)`, a planar form `ω` and a real neck path `γ` from
`1/2` to `2s`,

  `∫_{ERc} ω.f conj ω.f + ∫_{NR} ω.h conj ω.h
     = (i/2)(A₁ conj B₁ − B₁ conj A₁ + A₂ conj B₂ − B₂ conj A₂)`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex Metric MeasureTheory intervalIntegral
open scoped Interval ComplexConjugate

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero.Stokes

/-- The outer edge domain of the cut primitive. -/
abbrev Uout : Set ℂ := BotP ∪ TopP ∪ (LeftL ∪ LeftU) ∪ (RightL ∪ RightU)

theorem Uout_Dom : Uout ⊆ Dom := by
  rintro W (((h | h) | (h | h)) | (h | h))
  · exact BotP_Dom h
  · exact TopP_Dom h
  · exact LeftL_Dom h
  · exact LeftU_Dom h
  · exact RightL_Dom h
  · exact RightU_Dom h

theorem vert_mem_Uout {x y : ℝ} (hx : x = 1 / 4 ∨ x = 5 / 4) (hy : y ∈ Icc (1 / 4 : ℝ) (5 / 4)) :
    (x : ℂ) + y * I ∈ Uout := by
  obtain ⟨y0, y1⟩ := hy
  have hre : ((x : ℂ) + y * I).re = x := by simp
  have him : ((x : ℂ) + y * I).im = y := by simp
  by_cases a : y < 3 / 4 - 1 / 63
  · left; left; left; rw [mem_orect, hre, him]
    rcases hx with rfl | rfl <;> exact ⟨by norm_num, by norm_num, by linarith, a⟩
  by_cases b : 3 / 4 + 1 / 63 < y
  · left; left; right; rw [mem_orect, hre, him]
    rcases hx with rfl | rfl <;> exact ⟨by norm_num, by norm_num, b, by linarith⟩
  push_neg at a b
  by_cases c : y < 3 / 4
  · rcases hx with rfl | rfl
    · left; right; left; rw [mem_orect, hre, him]; exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩
    · right; left; rw [mem_orect, hre, him]; exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩
  · push_neg at c
    rcases hx with rfl | rfl
    · left; right; right; rw [mem_orect, hre, him]; exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩
    · right; right; rw [mem_orect, hre, him]; exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩

theorem horiz_mem_Uout {x y : ℝ} (hy : y = 1 / 4 ∨ y = 5 / 4) (hx : x ∈ Icc (1 / 4 : ℝ) (5 / 4)) :
    (x : ℂ) + y * I ∈ Uout := by
  obtain ⟨x0, x1⟩ := hx
  have hre : ((x : ℂ) + y * I).re = x := by simp
  have him : ((x : ℂ) + y * I).im = y := by simp
  rcases hy with rfl | rfl
  · left; left; left; rw [mem_orect, hre, him]; exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩
  · left; left; right; rw [mem_orect, hre, him]; exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩

/-- A real point of the neck. -/
theorem real_mem_NA {s r : ℝ} (hs : 0 < s) (h1 : s < |r|) (h2 : |r| < 1) : (r : ℂ) ∈ NA (s : ℂ) := by
  refine ⟨?_, ?_⟩ <;> simp only [sub_zero, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_s hs]
  · exact h1
  · exact h2

theorem mem_orect_of {a b c d : ℝ} {W : ℂ} (h1 : a < W.re) (h2 : W.re < b) (h3 : c < W.im)
    (h4 : W.im < d) : W ∈ orect a b c d := by rw [mem_orect]; exact ⟨h1, h2, h3, h4⟩

theorem mem_ann_of {p W : ℂ} (h : ‖W - p‖ = 1 / 32) : W ∈ annulus p (1 / 64) (1 / 16) :=
  ⟨by rw [h]; norm_num, by rw [h]; norm_num⟩

theorem R1_sub : ((134 / 256 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * I - Pt1 = ((6 / 256 : ℝ) : ℂ) := by
  apply Complex.ext <;> norm_num

theorem R2_sub : ((250 / 256 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * I - Pt2 = ((-6 / 256 : ℝ) : ℂ) := by
  apply Complex.ext <;> norm_num

set_option maxHeartbeats 4000000 in
/-- **The planar area identity for a form with arbitrary core period** (real positive
parameter, real neck path). -/
theorem planar_area_self {s : ℝ} (hs : 0 < s) (hs16 : s < 1 / 16) (ω : PlanarForm (s : ℂ))
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (hγ0 : γ 0 = 1 / 2) (hγ1 : γ 1 = 2 * (s : ℂ))
    (hγm : MapsTo γ (Icc 0 1) (NA (s : ℂ))) (hγr : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).im = 0) :
    (∫ W in ERc, ω.f W * conj (ω.f W)) + (∫ z in NR (s : ℂ), ω.h z * conj (ω.h z)) =
      (I / 2) * (ω.A1 * conj ω.B1 - ω.B1 * conj ω.A1 + ω.A2 * conj (ω.B2 γ) -
        ω.B2 γ * conj ω.A2) := by
  have hτ0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hτ : ‖(s : ℂ)‖ < 1 / 16 := by rw [norm_ofReal_s hs]; exact hs16
  obtain ⟨Fl, Fu, kB, kC, hFl, hFu, hA, hB, hC⟩ := exists_slit_primitives ω.hf
  obtain ⟨Hu, Hl, κ, hHu, hHl, hneg, hpos⟩ := exists_neck_branches hτ0 hτ ω.hh
  have oV : ∀ {A B C : Set ℂ} {p : ℂ}, IsOpen A → IsOpen B → IsOpen C →
      IsOpen ((A ∪ B ∪ C) ∩ annulus p (1 / 64) (1 / 16)) := fun a b c => isOpen_V a b c
  -- the special points
  set P0 : ℂ := Pt1 - 1 / 32 with hP0
  set P1 : ℂ := Pt1 + 1 / 32 with hP1
  set P2 : ℂ := Pt2 - 1 / 32 with hP2
  set P3 : ℂ := Pt2 + 1 / 32 with hP3
  have rP0 : P0.re = 1 / 2 - 1 / 32 := by simp [P0]
  have iP0 : P0.im = 3 / 4 := by simp [P0]
  have rP1 : P1.re = 1 / 2 + 1 / 32 := by simp [P1]
  have iP1 : P1.im = 3 / 4 := by simp [P1]
  have rP2 : P2.re = 1 - 1 / 32 := by simp [P2]
  have iP2 : P2.im = 3 / 4 := by simp [P2]
  have rP3 : P3.re = 1 + 1 / 32 := by simp [P3]
  have iP3 : P3.im = 3 / 4 := by simp [P3]
  have aP0 : P0 ∈ An1 := mem_ann_of (by simp [P0])
  have aP1 : P1 ∈ An1 := mem_ann_of (by simp [P1])
  have aP2 : P2 ∈ An2 := mem_ann_of (by simp [P2])
  have aP3 : P3 ∈ An2 := mem_ann_of (by simp [P3])
  have mP0L : P0 ∈ LeftL := mem_orect_of (by rw [rP0]; norm_num) (by rw [rP0]; norm_num)
    (by rw [iP0]; norm_num) (by rw [iP0]; norm_num)
  have mP0U : P0 ∈ LeftU := mem_orect_of (by rw [rP0]; norm_num) (by rw [rP0]; norm_num)
    (by rw [iP0]; norm_num) (by rw [iP0]; norm_num)
  have mP1L : P1 ∈ MidL := mem_orect_of (by rw [rP1]; norm_num) (by rw [rP1]; norm_num)
    (by rw [iP1]; norm_num) (by rw [iP1]; norm_num)
  have mP1U : P1 ∈ MidU := mem_orect_of (by rw [rP1]; norm_num) (by rw [rP1]; norm_num)
    (by rw [iP1]; norm_num) (by rw [iP1]; norm_num)
  have mP2L : P2 ∈ MidL := mem_orect_of (by rw [rP2]; norm_num) (by rw [rP2]; norm_num)
    (by rw [iP2]; norm_num) (by rw [iP2]; norm_num)
  have mP2U : P2 ∈ MidU := mem_orect_of (by rw [rP2]; norm_num) (by rw [rP2]; norm_num)
    (by rw [iP2]; norm_num) (by rw [iP2]; norm_num)
  have mP3L : P3 ∈ RightL := mem_orect_of (by rw [rP3]; norm_num) (by rw [rP3]; norm_num)
    (by rw [iP3]; norm_num) (by rw [iP3]; norm_num)
  have mP3U : P3 ∈ RightU := mem_orect_of (by rw [rP3]; norm_num) (by rw [rP3]; norm_num)
    (by rw [iP3]; norm_num) (by rw [iP3]; norm_num)
  -- the matching constants
  obtain ⟨c1l, hc1l⟩ := primitive_const (f := ω.f) (oV (isOpen_orect _ _ _ _) (isOpen_orect _ _ _ _)
    (isOpen_orect _ _ _ _)) preconnected_V1L ⟨P0, Or.inl (Or.inr mP0L), aP0⟩
    (F₁ := fun W => Hl (16 * (W - Pt1))) (F₂ := Fl)
    (fun W hW => hasDerivAt_comp1 ω hHl hW.2 (phi1_L hs hs16 hW)) (fun W hW => hFl W (V1L_UL hW))
  obtain ⟨c1u, hc1u⟩ := primitive_const (f := ω.f) (oV (isOpen_orect _ _ _ _) (isOpen_orect _ _ _ _)
    (isOpen_orect _ _ _ _)) preconnected_V1U ⟨P0, Or.inl (Or.inr mP0U), aP0⟩
    (F₁ := fun W => Hu (16 * (W - Pt1))) (F₂ := Fu)
    (fun W hW => hasDerivAt_comp1 ω hHu hW.2 (phi1_U hs hs16 hW)) (fun W hW => hFu W (V1U_UU hW))
  obtain ⟨c2l, hc2l⟩ := primitive_const (f := ω.f) (oV (isOpen_orect _ _ _ _) (isOpen_orect _ _ _ _)
    (isOpen_orect _ _ _ _)) preconnected_V2L ⟨P2, Or.inl (Or.inr mP2L), aP2⟩
    (F₁ := fun W => Hu ((s : ℂ) / (16 * (W - Pt2)))) (F₂ := Fl)
    (fun W hW => hasDerivAt_comp2 hτ0 ω hHu hW.2 (phi2_L hs hs16 hW)) (fun W hW => hFl W (V2L_UL hW))
  obtain ⟨c2u, hc2u⟩ := primitive_const (f := ω.f) (oV (isOpen_orect _ _ _ _) (isOpen_orect _ _ _ _)
    (isOpen_orect _ _ _ _)) preconnected_V2U ⟨P2, Or.inl (Or.inr mP2U), aP2⟩
    (F₁ := fun W => Hl ((s : ℂ) / (16 * (W - Pt2)))) (F₂ := Fu)
    (fun W hW => hasDerivAt_comp2 hτ0 ω hHl hW.2 (phi2_U hs hs16 hW)) (fun W hW => hFu W (V2U_UU hW))
  -- the neck values at the special points
  have v0 : 16 * (P0 - Pt1) = ((-1 / 2 : ℝ) : ℂ) := by simp only [P0]; push_cast; ring
  have v1 : 16 * (P1 - Pt1) = ((1 / 2 : ℝ) : ℂ) := by simp only [P1]; push_cast; ring
  have v2 : (s : ℂ) / (16 * (P2 - Pt2)) = ((-2 * s : ℝ) : ℂ) := by
    simp only [P2]; push_cast; field_simp; ring
  have v3 : (s : ℂ) / (16 * (P3 - Pt2)) = ((2 * s : ℝ) : ℂ) := by
    simp only [P3]; push_cast; field_simp; ring
  have rn : ∀ r : ℝ, s < |r| → |r| < 1 → r < 0 → Hu r = Hl r := fun r h1 h2 h3 =>
    hneg _ (real_mem_NA hs h1 h2) (by simp) (by simpa using h3)
  have rp : ∀ r : ℝ, s < |r| → |r| < 1 → 0 < r → Hu r = Hl r + κ := fun r h1 h2 h3 =>
    hpos _ (real_mem_NA hs h1 h2) (by simp) (by simpa using h3)
  have e0 : c1u = c1l := by
    have a1 := hc1l P0 ⟨Or.inl (Or.inr mP0L), aP0⟩
    have a2 := hc1u P0 ⟨Or.inl (Or.inr mP0U), aP0⟩
    have a3 := hA P0 ⟨mP0L, mP0U⟩
    rw [v0] at a1 a2
    have a4 := rn (-1 / 2) (by rw [abs_of_neg (by norm_num)]; linarith) (by norm_num [abs_of_neg])
      (by norm_num)
    linear_combination -a2 + a1 + a3 - a4
  have e1 : kB = κ := by
    have a1 := hc1l P1 ⟨Or.inr mP1L, aP1⟩
    have a2 := hc1u P1 ⟨Or.inr mP1U, aP1⟩
    have a3 := hB P1 ⟨mP1L, mP1U⟩
    rw [v1] at a1 a2
    have a4 := rp (1 / 2) (by rw [abs_of_pos (by norm_num)]; linarith) (by norm_num [abs_of_pos])
      (by norm_num)
    linear_combination -a3 + a2 - a1 + a4 + e0
  have e2 : c2u = c2l + kB := by
    have a1 := hc2l P2 ⟨Or.inl (Or.inr mP2L), aP2⟩
    have a2 := hc2u P2 ⟨Or.inl (Or.inr mP2U), aP2⟩
    have a3 := hB P2 ⟨mP2L, mP2U⟩
    rw [v2] at a1 a2
    have a4 := rn (-2 * s) (by rw [abs_of_neg (by linarith)]; linarith)
      (by rw [abs_of_neg (by linarith)]; linarith) (by linarith)
    linear_combination -a2 + a1 + a3 + a4
  have e3 : kC = 0 := by
    have a1 := hc2l P3 ⟨Or.inr mP3L, aP3⟩
    have a2 := hc2u P3 ⟨Or.inr mP3U, aP3⟩
    have a3 := hC P3 ⟨mP3L, mP3U⟩
    rw [v3] at a1 a2
    have a4 := rp (2 * s) (by rw [abs_of_pos (by linarith)]; linarith)
      (by rw [abs_of_pos (by linarith)]; linarith) (by linarith)
    linear_combination -a3 + a2 - a1 - a4 + e2 + e1
  have cHl : ContinuousOn Hl (HL (s : ℂ)) := fun z hz => (hHl z hz).continuousAt.continuousWithinAt
  have cHu : ContinuousOn Hu (HU (s : ℂ)) := fun z hz => (hHu z hz).continuousAt.continuousWithinAt
  -- Green on the cut exterior and the cut neck, and the matching of the squares
  have hW := exterior_green_slit ω ω hFl hFu hA hB hC
  have hN := neck_green_slit hs hs16 ω ω hHu hHl hneg hpos
  have hS1 := sq1_match_slit hs hs16 ω (Fl := Fl) (Fu := Fu) (c := c1l) hc1l
    (fun W hW => by rw [hc1u W hW, e0]) cHl cHu
  have hS2 := sq2_match_slit hs hs16 ω (Fl := Fl) (Fu := Fu) (c := c2l) (k := kB) hc2l
    (fun W hW => by rw [hc2u W hW, e2]; ring) cHl cHu
  -- the outer boundary
  set Fout : ℂ → ℂ := fun W => if W.im ≤ 3 / 4 then Fl W else Fu W with hFout
  have hpwF : pw (3 / 4) (fun W => conj (Fl W) * ω.f W) (fun W => conj (Fu W) * ω.f W) =
      fun W => conj (Fout W) * ω.f W := by
    funext W; simp only [pw, hFout]; split_ifs <;> rfl
  have hFo : ∀ W ∈ Uout, HasDerivAt Fout (ω.f W) W := by
    rintro W (((h | h) | (h | h)) | (h | h))
    · have he : Fout =ᶠ[𝓝 W] Fl := by
        filter_upwards [(isOpen_orect _ _ _ _).mem_nhds h] with W' hW'
        rw [mem_orect] at hW'; simp only [hFout]; rw [if_pos (by linarith [hW'.2.2.2])]
      exact (hFl W (Or.inl (Or.inl (Or.inl h)))).congr_of_eventuallyEq he
    · have he : Fout =ᶠ[𝓝 W] Fu := by
        filter_upwards [(isOpen_orect _ _ _ _).mem_nhds h] with W' hW'
        rw [mem_orect] at hW'; simp only [hFout]; rw [if_neg (by linarith [hW'.2.2.1])]
      exact (hFu W (Or.inl (Or.inl (Or.inl h)))).congr_of_eventuallyEq he
    · have he : Fout =ᶠ[𝓝 W] Fl := by
        filter_upwards [(isOpen_orect _ _ _ _).mem_nhds h] with W' hW'
        simp only [hFout]; split_ifs with h'
        · rfl
        · push_neg at h'
          have hm : W' ∈ LeftU := by
            rw [mem_orect] at hW' ⊢; exact ⟨hW'.1, hW'.2.1, by linarith, by linarith [hW'.2.2.2]⟩
          exact hA W' ⟨hW', hm⟩
      exact (hFl W (Or.inl (Or.inl (Or.inr h)))).congr_of_eventuallyEq he
    · have he : Fout =ᶠ[𝓝 W] Fu := by
        filter_upwards [(isOpen_orect _ _ _ _).mem_nhds h] with W' hW'
        simp only [hFout]; split_ifs with h'
        · have hm : W' ∈ LeftL := by
            rw [mem_orect] at hW' ⊢; exact ⟨hW'.1, hW'.2.1, by linarith [hW'.2.2.1], by linarith⟩
          exact (hA W' ⟨hm, hW'⟩).symm
        · rfl
      exact (hFu W (Or.inl (Or.inl (Or.inr h)))).congr_of_eventuallyEq he
    · have he : Fout =ᶠ[𝓝 W] Fl := by
        filter_upwards [(isOpen_orect _ _ _ _).mem_nhds h] with W' hW'
        simp only [hFout]; split_ifs with h'
        · rfl
        · push_neg at h'
          have hm : W' ∈ RightU := by
            rw [mem_orect] at hW' ⊢; exact ⟨hW'.1, hW'.2.1, by linarith, by linarith [hW'.2.2.2]⟩
          rw [hC W' ⟨hW', hm⟩, e3, add_zero]
      exact (hFl W (Or.inr h)).congr_of_eventuallyEq he
    · have he : Fout =ᶠ[𝓝 W] Fu := by
        filter_upwards [(isOpen_orect _ _ _ _).mem_nhds h] with W' hW'
        simp only [hFout]; split_ifs with h'
        · have hm : W' ∈ RightL := by
            rw [mem_orect] at hW' ⊢; exact ⟨hW'.1, hW'.2.1, by linarith [hW'.2.2.1], by linarith⟩
          rw [hC W' ⟨hm, hW'⟩, e3, add_zero]
        · rfl
      exact (hFu W (Or.inr h)).congr_of_eventuallyEq he
  have hOut := rectBdry_outer_gen ω ω Uout_Dom hFo
    (fun y hy => vert_mem_Uout (x := 1 / 4) (Or.inl rfl) hy)
    (fun y hy => vert_mem_Uout (x := 5 / 4) (Or.inr rfl) hy)
    (fun x hx => horiz_mem_Uout (y := 1 / 4) (Or.inl rfl) hx)
    (fun x hx => horiz_mem_Uout (y := 5 / 4) (Or.inr rfl) hx)
  rw [← hpwF] at hOut
  -- the jump of the neck primitive is `-A₂`
  have KL : ∀ z ∈ Esq ∩ {z | z.im ≤ 0}, z ∈ HL (s : ℂ) := fun z hz =>
    mem_HL_of (Esq_NA hs hs16 hz.1) hz.2
  have KU : ∀ z ∈ Esq ∩ {z | 0 ≤ z.im}, z ∈ HU (s : ℂ) := fun z hz =>
    mem_HU_of (Esq_NA hs hs16 hz.1) hz.2
  have z0 : ∀ r : ℝ, ((r : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = ((r : ℝ) : ℂ) := fun r => by simp
  have hκ : ω.A2 = -κ := by
    have h := rectBdry_pw_prims (Φ₁ := ω.h) (Φ₂ := ω.h) (P₁ := Hl) (P₂ := Hu) (x₀ := -3 / 8)
      (x₁ := 3 / 8) (y₀ := -3 / 8) (c := 0) (y₁ := 3 / 8) (by norm_num) (by norm_num)
      (ω.hh.continuousOn.mono fun z hz => (KL z hz).1) (ω.hh.continuousOn.mono fun z hz => (KU z hz).1)
      bdryLo_Esq bdryUp_Esq (fun W hW => hHl W (KL W hW)) (fun W hW => hHu W (KU W hW))
    have e : pw 0 ω.h ω.h = ω.h := by funext z; unfold pw; split_ifs <;> rfl
    rw [e, rectBdry_sqZ_circle (ω.hh.mono (annulus_quarter_subset_NA hτ)), z0, z0] at h
    have q1 := rp (3 / 8) (by rw [abs_of_pos (by norm_num)]; linarith) (by norm_num [abs_of_pos])
      (by norm_num)
    have q2 := rn (-3 / 8) (by rw [abs_of_neg (by norm_num)]; linarith) (by norm_num [abs_of_neg])
      (by norm_num)
    simp only [PlanarForm.A2]
    linear_combination h - q1 + q2
  -- the slit term on the second square
  have cinv : ContinuousOn (fun u : ℂ => (s : ℂ) / u) Esq :=
    continuousOn_const.div continuousOn_id fun u hu => by
      intro h0; have := (Esq_edgeZ hu).1; rw [h0, norm_zero] at this; linarith
  have hQ : rectBdry (pw 0 (fun _ => 0)
      (fun u => conj kB * (ω.h ((s : ℂ) / u) * (-((s : ℂ) / u ^ 2))))) (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) =
      conj kB * Hl ((s : ℂ) / ((-3 / 8 : ℝ) : ℂ)) - conj kB * Hl ((s : ℂ) / ((3 / 8 : ℝ) : ℂ)) := by
    have hne : ∀ u ∈ Esq, u ≠ 0 := fun u hu h0 => by
      have := (Esq_edgeZ hu).1; rw [h0, norm_zero] at this; linarith
    have cK : ContinuousOn (fun u => conj kB * (ω.h ((s : ℂ) / u) * (-((s : ℂ) / u ^ 2))))
        (Esq ∩ {z | 0 ≤ z.im}) :=
      (continuousOn_const.mul ((ω.hh.continuousOn.comp cinv fun u hu => Esq_inv_NA hs hs16 hu).mul
        (continuousOn_const.div (continuousOn_pow 2) fun u hu => pow_ne_zero 2 (hne u hu)).neg)).mono
        inter_subset_left
    have h := rectBdry_pw_prims (Φ₁ := fun _ => (0 : ℂ))
      (Φ₂ := fun u => conj kB * (ω.h ((s : ℂ) / u) * (-((s : ℂ) / u ^ 2))))
      (P₁ := fun _ => 0) (P₂ := fun u => conj kB * Hl ((s : ℂ) / u)) (x₀ := -3 / 8)
      (x₁ := 3 / 8) (y₀ := -3 / 8) (c := 0) (y₁ := 3 / 8) (K₁ := Esq ∩ {z | z.im ≤ 0})
      (by norm_num) (by norm_num) continuousOn_const cK bdryLo_Esq bdryUp_Esq
      (fun W _ => hasDerivAt_const _ _)
      (fun W hW => ((hHl _ (mem_HL_of (Esq_inv_NA hs hs16 hW.1) (im_div_nonpos hs hW.2))).comp W
        (hasDerivAt_inv_tau _ (hne W hW.1))).const_mul _)
    rw [h, z0, z0]
    ring
  -- the line integral between the squares
  set R1 : ℂ := ((134 / 256 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * I with hR1
  set R2 : ℂ := ((250 / 256 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * I with hR2
  have mid : ∀ x ∈ uIcc (134 / 256 : ℝ) (250 / 256), (x : ℂ) + ((3 / 4 : ℝ) : ℂ) * I ∈ MidU := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    exact mem_orect_of (by simp; linarith [hx.1]) (by simp; linarith [hx.2]) (by simp)
      (by simp)
  have hJB := horiz_ftc (G := Fu) (Φ := ω.f) (a := 134 / 256) (b := 250 / 256) (y := 3 / 4)
    (fun x hx => hFu _ (Or.inl (Or.inr (mid x hx))))
    (continuousOn_horiz ω.hf.continuousOn fun x hx => MidU_Dom (mid x hx))
  have dR1 : R1 - Pt1 = ((6 / 256 : ℝ) : ℂ) := R1_sub
  have dR2 : R2 - Pt2 = ((-6 / 256 : ℝ) : ℂ) := R2_sub
  have aR1 : R1 ∈ An1 := by
    have : ‖R1 - Pt1‖ = 6 / 256 := by rw [dR1, Complex.norm_real, Real.norm_eq_abs]; norm_num
    exact ⟨by rw [this]; norm_num, by rw [this]; norm_num⟩
  have aR2 : R2 ∈ An2 := by
    have : ‖R2 - Pt2‖ = 6 / 256 := by rw [dR2, Complex.norm_real, Real.norm_eq_abs]; norm_num
    exact ⟨by rw [this]; norm_num, by rw [this]; norm_num⟩
  have hFuR1 : Fu R1 = Hu ((3 / 8 : ℝ) : ℂ) + c1u := by
    rw [hc1u R1 ⟨Or.inr (mid _ (by rw [uIcc_of_le (by norm_num)]; norm_num)), aR1⟩, dR1]
    push_cast; ring_nf
  have hFuR2 : Fu R2 = Hl ((s : ℂ) / ((-3 / 8 : ℝ) : ℂ)) + c2u := by
    rw [hc2u R2 ⟨Or.inl (Or.inr (mid _ (by rw [uIcc_of_le (by norm_num)]; norm_num))), aR2⟩, dR2]
    push_cast; ring_nf
  rw [hFuR1, hFuR2] at hJB
  -- the line integral in the neck
  have h83 : (s : ℂ) / ((3 / 8 : ℝ) : ℂ) = ((8 * s / 3 : ℝ) : ℂ) := by push_cast; field_simp
  rw [h83] at hQ
  have hJN : (∫ x : ℝ in (8 * s / 3)..(3 / 8), ω.h x) =
      Hu ((3 / 8 : ℝ) : ℂ) - Hu ((8 * s / 3 : ℝ) : ℂ) := by
    have memU : ∀ x ∈ uIcc (8 * s / 3) (3 / 8 : ℝ), (x : ℂ) ∈ HU (s : ℂ) := by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      refine ⟨real_mem_NA hs (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1])
        (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2]), Or.inl ?_⟩
      simp only [ofReal_re]; linarith [hx.1]
    apply integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => Hu x)
    · intro x hx; exact (hHu _ (memU x hx)).comp_ofReal
    · exact ContinuousOn.intervalIntegrable (ω.hh.continuousOn.comp continuous_ofReal.continuousOn
        fun x hx => (memU x hx).1)
  have hp8 := rp (8 * s / 3) (by rw [abs_of_pos (by linarith)]; linarith)
    (by rw [abs_of_pos (by linarith)]; linarith) (by linarith)
  -- the crossing period
  have hγU : MapsTo γ (Icc 0 1) (HU (s : ℂ)) := by
    intro t ht
    refine ⟨hγm ht, Or.inl ?_⟩
    intro h0
    exact ne_zero_of_NA (hγm ht) (Complex.ext h0 (hγr t ht))
  have hB2 : ω.B2 γ = c1l - c2l := by
    unfold PlanarForm.B2
    rw [crossing_ftc_UU ω hFu, path_ftc hγ hγU hHu (ω.hh.continuousOn.mono fun z hz => hz.1), hγ0, hγ1]
    rw [← hP1, ← hP3, hc1u P1 ⟨Or.inr mP1U, aP1⟩, hc2u P3 ⟨Or.inr mP3U, aP3⟩, v1, v3]
    have h2 : 2 * (s : ℂ) = ((2 * s : ℝ) : ℂ) := by push_cast; ring
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h2, h12]
    have a4 := rp (2 * s) (by rw [abs_of_pos (by linarith)]; linarith)
      (by rw [abs_of_pos (by linarith)]; linarith) (by linarith)
    linear_combination a4 + e0 - e2 - e1
  -- the final algebra
  have ce1 : conj kB = conj κ := by rw [e1]
  have ce3 : conj kC = 0 := by rw [e3, map_zero]
  have cA2 : conj ω.A2 = -conj κ := by rw [hκ, map_neg]
  have cB2 : conj (ω.B2 γ) = conj c1l - conj c2l := by rw [hB2, map_sub]
  set X := ∫ W in ERc, conj (ω.f W) * ω.f W
  set Y := ∫ z in NR (s : ℂ), conj (ω.h z) * ω.h z
  set JC := ∫ x : ℝ in (262 / 256 : ℝ)..(5 / 4), ω.f (x + (3 / 4 : ℝ) * I)
  have key : 2 * I * (X + Y) = conj ω.A1 * ω.B1 - conj ω.B1 * ω.A1 + conj ω.A2 * ω.B2 γ -
      conj (ω.B2 γ) * ω.A2 := by
    linear_combination -hW - hN + hOut - hS1 - hS2 - hQ + conj kB * hJB + JC * ce3
      + conj κ * hJN
      + (Hl ((8 * s / 3 : ℝ) : ℂ) + c2u - Hu ((3 / 8 : ℝ) : ℂ) - c1u) * ce1
      - conj κ * hp8 + conj κ * e2 - conj κ * e0 + conj κ * e1 + (c2l - c1l) * cA2
      - conj ω.A2 * hB2 + ω.A2 * cB2
  have hX : (∫ W in ERc, ω.f W * conj (ω.f W)) = conj X := by
    rw [← integral_conj]; congr 1; funext W; simp [mul_comm]
  have hY : (∫ z in NR (s : ℂ), ω.h z * conj (ω.h z)) = conj Y := by
    rw [← integral_conj]; congr 1; funext z; simp [mul_comm]
  have kc := congrArg conj key
  simp only [map_mul, map_sub, map_add, map_ofNat, Complex.conj_I, Complex.conj_conj] at kc
  rw [hX, hY]
  linear_combination (I / 2) * kc + (conj X + conj Y) * Complex.I_sq

end ArithCoh.Jorgenson.Degeneration.PairZero.Stokes
