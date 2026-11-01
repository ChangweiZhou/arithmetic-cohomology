module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AreaSlitAlg

/-!
# The planar area identity for a form with nonzero core period

**Main theorem** `planar_area_self`: for a real positive parameter `τ = s` and a planar form `ω`
(no condition on its core period), and a real neck path `γ` from `1/2` to `2s`,

  `∫_{ERc} |ω.f|² + ∫_{NR} |ω.h|²
     = (i/2)(A₁ conj B₁ − B₁ conj A₁ + A₂ conj B₂ − B₂ conj A₂)`.

The slit primitives (`exists_slit_primitives`, `exists_neck_branches`) are matched on the overlap
annuli by constants `c₁`, `c₂` (`exists_match_constants`); Green on the cut exterior
(`exterior_green_slit`) and the cut neck (`neck_green_slit`) leave the slit contributions, which
the matching identifies with `conj A₂ · B₂` (the jump of the primitive across the slit is `−A₂`,
and the slit is homologous to the crossing cycle).
-/

@[expose] public noncomputable section

open Set Topology Filter Complex Metric MeasureTheory intervalIntegral
open scoped Interval ComplexConjugate

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero.Stokes

/-! ### Primitives through the neck coordinates on subsets -/

section Comp

variable {τ : ℂ} (hτ0 : τ ≠ 0) (hτ : ‖τ‖ < 1 / 16) (ω : PlanarForm τ)

theorem hasDerivAt_comp1 {D : Set ℂ} {H : ℂ → ℂ} (hH : ∀ z ∈ D, HasDerivAt H (ω.h z) z)
    {W : ℂ} (hW : W ∈ An1) (hD : 16 * (W - Pt1) ∈ D) :
    HasDerivAt (fun W => H (16 * (W - Pt1))) (ω.f W) W := by
  have hn := norm_sixteen_sub (W := W) (p := Pt1)
  have h1 : 1 / 4 < ‖16 * (W - Pt1)‖ := by rw [hn]; linarith [hW.1]
  have h2 : ‖16 * (W - Pt1)‖ < 1 := by rw [hn]; linarith [hW.2]
  have hd : HasDerivAt (fun W => 16 * (W - Pt1)) 16 W := by
    simpa using ((hasDerivAt_id W).sub_const Pt1).const_mul (16 : ℂ)
  have := (hH _ hD).comp W hd
  convert this using 1
  rw [ω.comp₁ _ h1 h2]
  rw [show Pt1 + (1 / 16 : ℂ) * (16 * (W - Pt1)) = W by ring]
  ring

include hτ0 in
theorem hasDerivAt_comp2 {D : Set ℂ} {H : ℂ → ℂ} (hH : ∀ z ∈ D, HasDerivAt H (ω.h z) z)
    {W : ℂ} (hW : W ∈ An2) (hD : τ / (16 * (W - Pt2)) ∈ D) :
    HasDerivAt (fun W => H (τ / (16 * (W - Pt2)))) (ω.f W) W := by
  have hn := norm_sixteen_sub (W := W) (p := Pt2)
  have h1 : 1 / 4 < ‖16 * (W - Pt2)‖ := by rw [hn]; linarith [hW.1]
  have h2 : ‖16 * (W - Pt2)‖ < 1 := by rw [hn]; linarith [hW.2]
  have hz : 16 * (W - Pt2) ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
  have hd : HasDerivAt (fun W => τ / (16 * (W - Pt2))) (-(τ / (16 * (W - Pt2)) ^ 2) * 16) W := by
    have h3 : HasDerivAt (fun W => 16 * (W - Pt2)) 16 W := by
      simpa using ((hasDerivAt_id W).sub_const Pt2).const_mul (16 : ℂ)
    have := (h3.inv hz).const_mul τ
    convert this using 1
    field_simp
  have := (hH _ hD).comp W hd
  convert this using 1
  rw [← mul_assoc, ω.comp₂ _ h1 h2]
  rw [show Pt2 + (1 / 16 : ℂ) * (16 * (W - Pt2)) = W by ring]
  ring

end Comp

/-! ### The matching regions -/

abbrev V1L : Set ℂ := (BotP ∪ LeftL ∪ MidL) ∩ An1
abbrev V1U : Set ℂ := (TopP ∪ LeftU ∪ MidU) ∩ An1
abbrev V2L : Set ℂ := (BotP ∪ MidL ∪ RightL) ∩ An2
abbrev V2U : Set ℂ := (TopP ∪ MidU ∪ RightU) ∩ An2

theorem isOpen_V {A B C : Set ℂ} {p : ℂ} (hA : IsOpen A) (hB : IsOpen B) (hC : IsOpen C) :
    IsOpen ((A ∪ B ∪ C) ∩ annulus p (1 / 64) (1 / 16)) :=
  ((hA.union hB).union hC).inter (isOpen_annulus _ _ _)

/-- Preconnectedness of a three-piece matching region. -/
theorem preconnected_V {A B C : Set ℂ} {p : ℂ} (hA : Convex ℝ A) (hB : Convex ℝ B) (hC : Convex ℝ C)
    (fA : ∀ W ∈ A, 1 / 64 < ‖W - p‖) (fB : ∀ W ∈ B, 1 / 64 < ‖W - p‖)
    (fC : ∀ W ∈ C, 1 / 64 < ‖W - p‖) (q₁ q₂ : ℂ) (h₁ : q₁ ∈ A ∩ B ∩ ball p (1 / 16))
    (h₂ : q₂ ∈ A ∩ C ∩ ball p (1 / 16)) :
    IsPreconnected ((A ∪ B ∪ C) ∩ annulus p (1 / 64) (1 / 16)) := by
  have e : (A ∪ B ∪ C) ∩ annulus p (1 / 64) (1 / 16) =
      (A ∩ ball p (1 / 16)) ∪ (B ∩ ball p (1 / 16)) ∪ (C ∩ ball p (1 / 16)) := by
    rw [union_inter_distrib_right, union_inter_distrib_right, annulus_inter_eq fA,
      annulus_inter_eq fB, annulus_inter_eq fC]
  rw [e]
  have cA := (hA.inter (convex_ball p (1 / 16))).isPreconnected
  have cB := (hB.inter (convex_ball p (1 / 16))).isPreconnected
  have cC := (hC.inter (convex_ball p (1 / 16))).isPreconnected
  have u1 := IsPreconnected.union q₁ (show q₁ ∈ A ∩ ball p (1 / 16) from ⟨h₁.1.1, h₁.2⟩)
    (show q₁ ∈ B ∩ ball p (1 / 16) from ⟨h₁.1.2, h₁.2⟩) cA cB
  exact IsPreconnected.union q₂ (Or.inl (show q₂ ∈ A ∩ ball p (1 / 16) from ⟨h₂.1.1, h₂.2⟩))
    (show q₂ ∈ C ∩ ball p (1 / 16) from ⟨h₂.1.2, h₂.2⟩) u1 cC

theorem preconnected_V1L : IsPreconnected V1L :=
  preconnected_V (convex_orect _ _ _ _) (convex_orect _ _ _ _) (convex_orect _ _ _ _)
    (far_im (by norm_num) (Or.inl (by simp; norm_num))) (far_re (by norm_num) (Or.inl (by simp; norm_num)))
    (far_re (by norm_num) (Or.inr (by simp; norm_num))) ⟨47 / 100, 3 / 4 - 1 / 55⟩ ⟨53 / 100, 3 / 4 - 1 / 55⟩
    ⟨⟨mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
      pt_ball1 (by norm_num [abs_of_neg, abs_of_pos])⟩
    ⟨⟨mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
      pt_ball1 (by norm_num [abs_of_neg, abs_of_pos])⟩

theorem preconnected_V1U : IsPreconnected V1U :=
  preconnected_V (convex_orect _ _ _ _) (convex_orect _ _ _ _) (convex_orect _ _ _ _)
    (far_im (by norm_num) (Or.inr (by simp; norm_num))) (far_re (by norm_num) (Or.inl (by simp; norm_num)))
    (far_re (by norm_num) (Or.inr (by simp; norm_num))) ⟨47 / 100, 3 / 4 + 1 / 55⟩ ⟨53 / 100, 3 / 4 + 1 / 55⟩
    ⟨⟨mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
      pt_ball1 (by norm_num [abs_of_neg, abs_of_pos])⟩
    ⟨⟨mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
      pt_ball1 (by norm_num [abs_of_neg, abs_of_pos])⟩

theorem preconnected_V2L : IsPreconnected V2L :=
  preconnected_V (convex_orect _ _ _ _) (convex_orect _ _ _ _) (convex_orect _ _ _ _)
    (far_im (by norm_num) (Or.inl (by simp; norm_num))) (far_re (by norm_num) (Or.inl (by simp; norm_num)))
    (far_re (by norm_num) (Or.inr (by simp; norm_num))) ⟨97 / 100, 3 / 4 - 1 / 55⟩ ⟨103 / 100, 3 / 4 - 1 / 55⟩
    ⟨⟨mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
      pt_ball2 (by norm_num [abs_of_neg, abs_of_pos])⟩
    ⟨⟨mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
      pt_ball2 (by norm_num [abs_of_neg, abs_of_pos])⟩

theorem preconnected_V2U : IsPreconnected V2U :=
  preconnected_V (convex_orect _ _ _ _) (convex_orect _ _ _ _) (convex_orect _ _ _ _)
    (far_im (by norm_num) (Or.inr (by simp; norm_num))) (far_re (by norm_num) (Or.inl (by simp; norm_num)))
    (far_re (by norm_num) (Or.inr (by simp; norm_num))) ⟨97 / 100, 3 / 4 + 1 / 55⟩ ⟨103 / 100, 3 / 4 + 1 / 55⟩
    ⟨⟨mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
      pt_ball2 (by norm_num [abs_of_neg, abs_of_pos])⟩
    ⟨⟨mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
      pt_ball2 (by norm_num [abs_of_neg, abs_of_pos])⟩

theorem V1L_UL : V1L ⊆ UL := fun W h => by
  rcases h.1 with (h1 | h1) | h1
  · exact Or.inl (Or.inl (Or.inl h1))
  · exact Or.inl (Or.inl (Or.inr h1))
  · exact Or.inl (Or.inr h1)
theorem V1U_UU : V1U ⊆ UU := fun W h => by
  rcases h.1 with (h1 | h1) | h1
  · exact Or.inl (Or.inl (Or.inl h1))
  · exact Or.inl (Or.inl (Or.inr h1))
  · exact Or.inl (Or.inr h1)
theorem V2L_UL : V2L ⊆ UL := fun W h => by
  rcases h.1 with (h1 | h1) | h1
  · exact Or.inl (Or.inl (Or.inl h1))
  · exact Or.inl (Or.inr h1)
  · exact Or.inr h1
theorem V2U_UU : V2U ⊆ UU := fun W h => by
  rcases h.1 with (h1 | h1) | h1
  · exact Or.inl (Or.inl (Or.inl h1))
  · exact Or.inl (Or.inr h1)
  · exact Or.inr h1

/-! ### The neck coordinates of the matching regions -/

section Phi

variable {s : ℝ} (hs : 0 < s) (hs16 : s < 1 / 16)

theorem re16 (W p : ℂ) : (16 * (W - p)).re = 16 * (W.re - p.re) := by simp
theorem im16 (W p : ℂ) : (16 * (W - p)).im = 16 * (W.im - p.im) := by simp

include hs hs16 in
theorem mem_NA_16 {W p : ℂ} (h : W ∈ annulus p (1 / 64) (1 / 16)) : 16 * (W - p) ∈ NA (s : ℂ) := by
  have hn := norm_sixteen_sub (W := W) (p := p)
  refine mem_NA_of (τ := (s : ℂ)) (by rw [norm_ofReal_s hs]; exact hs16) ?_ ?_ <;> rw [hn]
  · linarith [h.1]
  · linarith [h.2]

include hs hs16 in
theorem phi1_L {W : ℂ} (h : W ∈ V1L) : 16 * (W - Pt1) ∈ HL (s : ℂ) := by
  refine ⟨mem_NA_16 hs hs16 h.2, ?_⟩
  rcases h.1 with (h1 | h1) | h1 <;> rw [mem_orect] at h1
  · right; rw [im16]; simp only [Pt1_im]; linarith [h1.2.2.2]
  · left; rw [re16]; simp only [Pt1_re]; intro h; linarith [h1.2.1]
  · left; rw [re16]; simp only [Pt1_re]; intro h; linarith [h1.1]

include hs hs16 in
theorem phi1_U {W : ℂ} (h : W ∈ V1U) : 16 * (W - Pt1) ∈ HU (s : ℂ) := by
  refine ⟨mem_NA_16 hs hs16 h.2, ?_⟩
  rcases h.1 with (h1 | h1) | h1 <;> rw [mem_orect] at h1
  · right; rw [im16]; simp only [Pt1_im]; linarith [h1.2.2.1]
  · left; rw [re16]; simp only [Pt1_re]; intro h; linarith [h1.2.1]
  · left; rw [re16]; simp only [Pt1_re]; intro h; linarith [h1.1]

include hs hs16 in
theorem mem_NA_inv16 {W : ℂ} (h : W ∈ An2) : (s : ℂ) / (16 * (W - Pt2)) ∈ NA (s : ℂ) := by
  have hn := norm_sixteen_sub (W := W) (p := Pt2)
  have hτ0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  exact inv_mem_NA hτ0 (by rw [norm_ofReal_s hs]; exact hs16) (by rw [hn]; linarith [h.1])
    (by rw [hn]; linarith [h.2])

include hs hs16 in
theorem phi2_L {W : ℂ} (h : W ∈ V2L) : (s : ℂ) / (16 * (W - Pt2)) ∈ HU (s : ℂ) := by
  refine ⟨mem_NA_inv16 hs hs16 h.2, ?_⟩
  have hu0 : 16 * (W - Pt2) ≠ 0 := by
    intro h0; have := h.2.1; rw [show W - Pt2 = 0 by simpa using h0, norm_zero] at this; norm_num at this
  have hn : 0 < normSq (16 * (W - Pt2)) := normSq_pos.mpr hu0
  rcases h.1 with (h1 | h1) | h1 <;> rw [mem_orect] at h1
  · right; rw [div_real_im, im16]; simp only [Pt2_im]
    apply div_pos _ hn; nlinarith [h1.2.2.2]
  · left; rw [div_real_re, re16]; simp only [Pt2_re]
    exact div_ne_zero (mul_ne_zero hs.ne' (by intro h; linarith [h1.2.1])) hn.ne'
  · left; rw [div_real_re, re16]; simp only [Pt2_re]
    exact div_ne_zero (mul_ne_zero hs.ne' (by intro h; linarith [h1.1])) hn.ne'

include hs hs16 in
theorem phi2_U {W : ℂ} (h : W ∈ V2U) : (s : ℂ) / (16 * (W - Pt2)) ∈ HL (s : ℂ) := by
  refine ⟨mem_NA_inv16 hs hs16 h.2, ?_⟩
  have hu0 : 16 * (W - Pt2) ≠ 0 := by
    intro h0; have := h.2.1; rw [show W - Pt2 = 0 by simpa using h0, norm_zero] at this; norm_num at this
  have hn : 0 < normSq (16 * (W - Pt2)) := normSq_pos.mpr hu0
  rcases h.1 with (h1 | h1) | h1 <;> rw [mem_orect] at h1
  · right; rw [div_real_im, im16]; simp only [Pt2_im]
    apply div_neg_of_neg_of_pos _ hn; nlinarith [h1.2.2.1]
  · left; rw [div_real_re, re16]; simp only [Pt2_re]
    exact div_ne_zero (mul_ne_zero hs.ne' (by intro h; linarith [h1.2.1])) hn.ne'
  · left; rw [div_real_re, re16]; simp only [Pt2_re]
    exact div_ne_zero (mul_ne_zero hs.ne' (by intro h; linarith [h1.1])) hn.ne'

end Phi

/-! ### The edges of the neck square -/

/-- The four edges of `[-3/8, 3/8]²`. -/
def Esq : Set ℂ := {z | z ∈ cSqZ ∧ (3 / 8 ≤ |z.re| ∨ 3 / 8 ≤ |z.im|)}

theorem bdry_mem_Esq {x y : ℝ} (hx : x ∈ [[(-3 / 8 : ℝ), 3 / 8]]) (hy : y ∈ [[(-3 / 8 : ℝ), 3 / 8]])
    (h : x = -3 / 8 ∨ x = 3 / 8 ∨ y = -3 / 8 ∨ y = 3 / 8) : (x : ℂ) + y * I ∈ Esq := by
  rw [uIcc_of_le (by norm_num)] at hx hy
  refine ⟨mem_rect_of hx hy, ?_⟩
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  rcases h with h | h | h | h <;> rw [h] <;> norm_num [abs_of_neg, abs_of_pos]

theorem bdryLo_Esq : BdryLo (Esq ∩ {z | z.im ≤ 0}) (-3 / 8) (3 / 8) (-3 / 8) 0 := by
  refine ⟨fun x hx => ⟨bdry_mem_Esq hx (by rw [uIcc_of_le (by norm_num)]; norm_num)
    (Or.inr (Or.inr (Or.inl rfl))), by simp; norm_num⟩, fun y hy => ?_⟩
  rw [uIcc_of_le (by norm_num)] at hy
  have hy' : y ∈ [[(-3 / 8 : ℝ), 3 / 8]] := by
    rw [uIcc_of_le (by norm_num)]; exact ⟨hy.1, by linarith [hy.2]⟩
  refine ⟨⟨bdry_mem_Esq (by rw [uIcc_of_le (by norm_num)]; norm_num) hy' (Or.inl rfl), ?_⟩,
    ⟨bdry_mem_Esq (by rw [uIcc_of_le (by norm_num)]; norm_num) hy' (Or.inr (Or.inl rfl)), ?_⟩⟩ <;>
    simpa using hy.2

theorem bdryUp_Esq : BdryUp (Esq ∩ {z | 0 ≤ z.im}) (-3 / 8) (3 / 8) 0 (3 / 8) := by
  refine ⟨fun x hx => ⟨bdry_mem_Esq hx (by rw [uIcc_of_le (by norm_num)]; norm_num)
    (Or.inr (Or.inr (Or.inr rfl))), by simp; norm_num⟩, fun y hy => ?_⟩
  rw [uIcc_of_le (by norm_num)] at hy
  have hy' : y ∈ [[(-3 / 8 : ℝ), 3 / 8]] := by
    rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith [hy.1], hy.2⟩
  refine ⟨⟨bdry_mem_Esq (by rw [uIcc_of_le (by norm_num)]; norm_num) hy' (Or.inl rfl), ?_⟩,
    ⟨bdry_mem_Esq (by rw [uIcc_of_le (by norm_num)]; norm_num) hy' (Or.inr (Or.inl rfl)), ?_⟩⟩ <;>
    simpa using hy.1

theorem bdryIn_Esq : BdryIn Esq (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) :=
  ⟨fun x hx => ⟨bdry_mem_Esq hx (by rw [uIcc_of_le (by norm_num)]; norm_num)
      (Or.inr (Or.inr (Or.inl rfl))),
    bdry_mem_Esq hx (by rw [uIcc_of_le (by norm_num)]; norm_num) (Or.inr (Or.inr (Or.inr rfl)))⟩,
   fun y hy => ⟨bdry_mem_Esq (by rw [uIcc_of_le (by norm_num)]; norm_num) hy (Or.inl rfl),
    bdry_mem_Esq (by rw [uIcc_of_le (by norm_num)]; norm_num) hy (Or.inr (Or.inl rfl))⟩⟩

theorem Esq_edgeZ : Esq ⊆ edgeZ := fun z hz =>
  ⟨by rcases hz.2 with h | h
      · exact h.trans (Complex.abs_re_le_norm z)
      · exact h.trans (Complex.abs_im_le_norm z),
    norm_le_of_cSqZ hz.1⟩

theorem Esq_bounds {z : ℂ} (hz : z ∈ Esq) : |z.re| ≤ 3 / 8 ∧ |z.im| ≤ 3 / 8 := by
  have h := hz.1
  rw [mem_reProdIm, mem_Icc, mem_Icc] at h
  exact ⟨abs_le.mpr ⟨by linarith [h.1.1], h.1.2⟩, abs_le.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩

theorem An_of_Esq {p z : ℂ} (hz : z ∈ Esq) :
    p + ((1 / 16 : ℝ) : ℂ) * z ∈ annulus p (1 / 64) (1 / 16) := by
  have e : ‖p + ((1 / 16 : ℝ) : ℂ) * z - p‖ = ‖z‖ / 16 := by
    rw [add_sub_cancel_left, norm_mul]; norm_num; ring
  have h1 := (Esq_edgeZ hz).1
  have h2 := (Esq_edgeZ hz).2
  exact ⟨by rw [e]; linarith, by rw [e]; linarith⟩

theorem affine_re (p z : ℂ) : (p + ((1 / 16 : ℝ) : ℂ) * z).re = p.re + z.re / 16 := by
  simp; ring
theorem affine_im (p z : ℂ) : (p + ((1 / 16 : ℝ) : ℂ) * z).im = p.im + z.im / 16 := by
  simp; ring

theorem Esq_V1L {z : ℂ} (hz : z ∈ Esq) (him : z.im ≤ 0) : Pt1 + ((1 / 16 : ℝ) : ℂ) * z ∈ V1L := by
  refine ⟨?_, An_of_Esq hz⟩
  obtain ⟨hr, hi⟩ := Esq_bounds hz
  rw [abs_le] at hr hi
  by_cases hb : z.im < -(16 / 63)
  · left; left; rw [mem_orect, affine_re, affine_im]; simp only [Pt1_re, Pt1_im]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · push_neg at hb
    have hre : 3 / 8 ≤ |z.re| := by
      rcases hz.2 with h | h
      · exact h
      · exfalso; rw [abs_of_nonpos him] at h; linarith
    rcases le_abs'.mp hre with h | h
    · left; right; rw [mem_orect, affine_re, affine_im]; simp only [Pt1_re, Pt1_im]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · right; rw [mem_orect, affine_re, affine_im]; simp only [Pt1_re, Pt1_im]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Esq_V1U {z : ℂ} (hz : z ∈ Esq) (him : 0 ≤ z.im) : Pt1 + ((1 / 16 : ℝ) : ℂ) * z ∈ V1U := by
  refine ⟨?_, An_of_Esq hz⟩
  obtain ⟨hr, hi⟩ := Esq_bounds hz
  rw [abs_le] at hr hi
  by_cases hb : 16 / 63 < z.im
  · left; left; rw [mem_orect, affine_re, affine_im]; simp only [Pt1_re, Pt1_im]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · push_neg at hb
    have hre : 3 / 8 ≤ |z.re| := by
      rcases hz.2 with h | h
      · exact h
      · exfalso; rw [abs_of_nonneg him] at h; linarith
    rcases le_abs'.mp hre with h | h
    · left; right; rw [mem_orect, affine_re, affine_im]; simp only [Pt1_re, Pt1_im]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · right; rw [mem_orect, affine_re, affine_im]; simp only [Pt1_re, Pt1_im]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Esq_V2L {z : ℂ} (hz : z ∈ Esq) (him : z.im ≤ 0) : Pt2 + ((1 / 16 : ℝ) : ℂ) * z ∈ V2L := by
  refine ⟨?_, An_of_Esq hz⟩
  obtain ⟨hr, hi⟩ := Esq_bounds hz
  rw [abs_le] at hr hi
  by_cases hb : z.im < -(16 / 63)
  · left; left; rw [mem_orect, affine_re, affine_im]; simp only [Pt2_re, Pt2_im]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · push_neg at hb
    have hre : 3 / 8 ≤ |z.re| := by
      rcases hz.2 with h | h
      · exact h
      · exfalso; rw [abs_of_nonpos him] at h; linarith
    rcases le_abs'.mp hre with h | h
    · left; right; rw [mem_orect, affine_re, affine_im]; simp only [Pt2_re, Pt2_im]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · right; rw [mem_orect, affine_re, affine_im]; simp only [Pt2_re, Pt2_im]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Esq_V2U {z : ℂ} (hz : z ∈ Esq) (him : 0 ≤ z.im) : Pt2 + ((1 / 16 : ℝ) : ℂ) * z ∈ V2U := by
  refine ⟨?_, An_of_Esq hz⟩
  obtain ⟨hr, hi⟩ := Esq_bounds hz
  rw [abs_le] at hr hi
  by_cases hb : 16 / 63 < z.im
  · left; left; rw [mem_orect, affine_re, affine_im]; simp only [Pt2_re, Pt2_im]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · push_neg at hb
    have hre : 3 / 8 ≤ |z.re| := by
      rcases hz.2 with h | h
      · exact h
      · exfalso; rw [abs_of_nonneg him] at h; linarith
    rcases le_abs'.mp hre with h | h
    · left; right; rw [mem_orect, affine_re, affine_im]; simp only [Pt2_re, Pt2_im]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · right; rw [mem_orect, affine_re, affine_im]; simp only [Pt2_re, Pt2_im]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Matching the squares -/

section Match

variable {s : ℝ} (hs : 0 < s) (hs16 : s < 1 / 16) (η : PlanarForm (s : ℂ))

include hs hs16 in
theorem Esq_NA {z : ℂ} (hz : z ∈ Esq) : z ∈ NA (s : ℂ) :=
  ⟨by rw [sub_zero, norm_ofReal_s hs]; linarith [(Esq_edgeZ hz).1],
    by rw [sub_zero]; linarith [(Esq_edgeZ hz).2]⟩

include hs hs16 in
theorem Esq_inv_NA {z : ℂ} (hz : z ∈ Esq) : (s : ℂ) / z ∈ NA (s : ℂ) := by
  have hτ0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  exact inv_mem_NA hτ0 (by rw [norm_ofReal_s hs]; exact hs16) (by linarith [(Esq_edgeZ hz).1])
    (by linarith [(Esq_edgeZ hz).2])

include hs hs16 in
/-- **Matching the first square** for the cut primitives. -/
theorem sq1_match_slit {Fl Fu Hl Hu : ℂ → ℂ} {c : ℂ}
    (hl : ∀ W ∈ V1L, Fl W = Hl (16 * (W - Pt1)) + c) (hu : ∀ W ∈ V1U, Fu W = Hu (16 * (W - Pt1)) + c)
    (cHl : ContinuousOn Hl (HL (s : ℂ))) (cHu : ContinuousOn Hu (HU (s : ℂ))) :
    rectBdry (pw (3 / 4) (fun W => conj (Fl W) * η.f W) (fun W => conj (Fu W) * η.f W))
        (122 / 256) (134 / 256) (186 / 256) (198 / 256) =
      rectBdry (pw 0 (fun z => conj (Hl z) * η.h z) (fun z => conj (Hu z) * η.h z))
        (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) + conj c * η.A2 := by
  have hτ : ‖(s : ℂ)‖ < 1 / 16 := by rw [norm_ofReal_s hs]; exact hs16
  have ha := rectBdry_affine (pw (3 / 4) (fun W => conj (Fl W) * η.f W) (fun W => conj (Fu W) * η.f W))
    Pt1 (1 / 16) (-3 / 8) (3 / 8) (-3 / 8) (3 / 8)
  rw [show (122 / 256 : ℝ) = Pt1.re + 1 / 16 * (-3 / 8) by simp; norm_num,
    show (134 / 256 : ℝ) = Pt1.re + 1 / 16 * (3 / 8) by simp; norm_num,
    show (186 / 256 : ℝ) = Pt1.im + 1 / 16 * (-3 / 8) by simp; norm_num,
    show (198 / 256 : ℝ) = Pt1.im + 1 / 16 * (3 / 8) by simp; norm_num, ha]
  have KL : Esq ∩ {z | z.im ≤ 0} ⊆ HL (s : ℂ) := fun z hz => mem_HL_of (Esq_NA hs hs16 hz.1) hz.2
  have KU : Esq ∩ {z | 0 ≤ z.im} ⊆ HU (s : ℂ) := fun z hz => mem_HU_of (Esq_NA hs hs16 hz.1) hz.2
  have chN : ContinuousOn η.h (Esq ∩ {z | z.im ≤ 0}) := η.hh.continuousOn.mono fun z hz => (KL hz).1
  have chN' : ContinuousOn η.h (Esq ∩ {z | 0 ≤ z.im}) := η.hh.continuousOn.mono fun z hz => (KU hz).1
  rw [rectBdry_congr (Φ₂ := fun z => (16 : ℂ) * pw 0 (fun z => conj (Hl z) * η.h z + conj c * η.h z)
      (fun z => conj (Hu z) * η.h z + conj c * η.h z) z) bdryIn_Esq,
    rectBdry_const_mul, rectBdry_pw_add (A := fun z => conj (Hl z) * η.h z)
      (B := fun z => conj c * η.h z) (C := fun z => conj (Hu z) * η.h z)
      (D := fun z => conj c * η.h z) (by norm_num) (by norm_num)
      (((continuous_conj.comp_continuousOn cHl).mono KL).mul chN) (continuousOn_const.mul chN)
      (((continuous_conj.comp_continuousOn cHu).mono KU).mul chN') (continuousOn_const.mul chN')
      bdryLo_Esq bdryUp_Esq]
  · have e : pw 0 (fun z => conj c * η.h z) (fun z => conj c * η.h z) = fun z => conj c * η.h z := by
      funext z; unfold pw; split_ifs <;> rfl
    rw [e, rectBdry_const_mul, rectBdry_sqZ_circle (η.hh.mono (annulus_quarter_subset_NA hτ))]
    simp only [PlanarForm.A2]
    push_cast
    ring
  · intro z hz
    have h1 : 1 / 4 < ‖z‖ := by linarith [(Esq_edgeZ hz).1]
    have h2 : ‖z‖ < 1 := by linarith [(Esq_edgeZ hz).2]
    have hzW : 16 * (Pt1 + ((1 / 16 : ℝ) : ℂ) * z - Pt1) = z := by push_cast; ring
    have hf : η.f (Pt1 + ((1 / 16 : ℝ) : ℂ) * z) = 16 * η.h z := by
      rw [η.comp₁ z h1 h2]; push_cast; ring
    have him : (Pt1 + ((1 / 16 : ℝ) : ℂ) * z).im ≤ 3 / 4 ↔ z.im ≤ 0 := by
      rw [affine_im]; simp only [Pt1_im]; constructor <;> intro h <;> linarith
    unfold pw
    by_cases h : z.im ≤ 0
    · rw [if_pos (him.mpr h), if_pos h]; beta_reduce
      rw [hl _ (Esq_V1L hz h), hzW, hf, map_add]; ring
    · have h' : 0 ≤ z.im := le_of_lt (not_le.mp h)
      rw [if_neg (fun h'' => h (him.mp h'')), if_neg h]; beta_reduce
      rw [hu _ (Esq_V1U hz h'), hzW, hf, map_add]; ring

include hs hs16 in
/-- **Matching the second square** for the cut primitives (the upper constant differs by `k`). -/
theorem sq2_match_slit {Fl Fu Hl Hu : ℂ → ℂ} {c k : ℂ}
    (hl : ∀ W ∈ V2L, Fl W = Hu ((s : ℂ) / (16 * (W - Pt2))) + c)
    (hu : ∀ W ∈ V2U, Fu W = Hl ((s : ℂ) / (16 * (W - Pt2))) + c + k)
    (cHl : ContinuousOn Hl (HL (s : ℂ))) (cHu : ContinuousOn Hu (HU (s : ℂ))) :
    rectBdry (pw (3 / 4) (fun W => conj (Fl W) * η.f W) (fun W => conj (Fu W) * η.f W))
        (250 / 256) (262 / 256) (186 / 256) (198 / 256) =
      rectBdry (pw 0 (fun u => conj (Hu ((s : ℂ) / u)) * η.h ((s : ℂ) / u) * (-((s : ℂ) / u ^ 2)))
        (fun u => conj (Hl ((s : ℂ) / u)) * η.h ((s : ℂ) / u) * (-((s : ℂ) / u ^ 2))))
        (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) - conj c * η.A2 +
        rectBdry (pw 0 (fun _ => 0) (fun u => conj k * (η.h ((s : ℂ) / u) * (-((s : ℂ) / u ^ 2)))))
          (-3 / 8) (3 / 8) (-3 / 8) (3 / 8) := by
  have hτ : ‖(s : ℂ)‖ < 1 / 16 := by rw [norm_ofReal_s hs]; exact hs16
  have hτ0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have ha := rectBdry_affine (pw (3 / 4) (fun W => conj (Fl W) * η.f W) (fun W => conj (Fu W) * η.f W))
    Pt2 (1 / 16) (-3 / 8) (3 / 8) (-3 / 8) (3 / 8)
  rw [show (250 / 256 : ℝ) = Pt2.re + 1 / 16 * (-3 / 8) by simp; norm_num,
    show (262 / 256 : ℝ) = Pt2.re + 1 / 16 * (3 / 8) by simp; norm_num,
    show (186 / 256 : ℝ) = Pt2.im + 1 / 16 * (-3 / 8) by simp; norm_num,
    show (198 / 256 : ℝ) = Pt2.im + 1 / 16 * (3 / 8) by simp; norm_num, ha]
  set K : ℂ → ℂ := fun u => η.h ((s : ℂ) / u) * (-((s : ℂ) / u ^ 2)) with hKdef
  -- holomorphy of `K` on `1/4 < |u| < 1`
  have hinv : ∀ u ∈ annulus (0 : ℂ) (1 / 4) 1, u ≠ 0 ∧ (s : ℂ) / u ∈ NA (s : ℂ) := by
    intro u hu
    have h1 : 1 / 4 < ‖u‖ := by simpa using hu.1
    have h2 : ‖u‖ < 1 := by simpa using hu.2
    exact ⟨norm_pos_iff.mp (by linarith), inv_mem_NA hτ0 hτ h1 h2⟩
  have hdK : DifferentiableOn ℂ K (annulus 0 (1 / 4) 1) := by
    intro u hu
    obtain ⟨h0, hA⟩ := hinv u hu
    have hd1 : DifferentiableAt ℂ (fun u => η.h ((s : ℂ) / u)) u :=
      ((η.hh _ hA).differentiableAt ((isOpen_annulus 0 _ 1).mem_nhds hA)).comp u
        (hasDerivAt_inv_tau _ h0).differentiableAt
    exact (hd1.mul (hasDerivAt_neg_tau_sq _ h0).differentiableAt).differentiableWithinAt
  have EA : Esq ⊆ annulus (0 : ℂ) (1 / 4) 1 := fun z hz =>
    ⟨by simp only [sub_zero]; linarith [(Esq_edgeZ hz).1], by simp only [sub_zero]; linarith [(Esq_edgeZ hz).2]⟩
  have cK : ContinuousOn K Esq := hdK.continuousOn.mono EA
  have KL : ∀ u ∈ Esq ∩ {z | z.im ≤ 0}, (s : ℂ) / u ∈ HU (s : ℂ) := fun u hu =>
    mem_HU_of (Esq_inv_NA hs hs16 hu.1) (im_div_nonneg hs hu.2)
  have KU : ∀ u ∈ Esq ∩ {z | 0 ≤ z.im}, (s : ℂ) / u ∈ HL (s : ℂ) := fun u hu =>
    mem_HL_of (Esq_inv_NA hs hs16 hu.1) (im_div_nonpos hs hu.2)
  have cinv : ContinuousOn (fun u : ℂ => (s : ℂ) / u) Esq :=
    continuousOn_const.div continuousOn_id fun u hu => (hinv u (EA hu)).1
  have cA : ContinuousOn (fun u => conj (Hu ((s : ℂ) / u)) * K u) (Esq ∩ {z | z.im ≤ 0}) :=
    (continuous_conj.comp_continuousOn (cHu.comp (cinv.mono inter_subset_left) KL)).mul
      (cK.mono inter_subset_left)
  have cC : ContinuousOn (fun u => conj (Hl ((s : ℂ) / u)) * K u) (Esq ∩ {z | 0 ≤ z.im}) :=
    (continuous_conj.comp_continuousOn (cHl.comp (cinv.mono inter_subset_left) KU)).mul
      (cK.mono inter_subset_left)
  rw [rectBdry_congr (Φ₂ := fun u => (16 : ℂ) * pw 0
      (fun u => conj (Hu ((s : ℂ) / u)) * K u + (conj c * K u + 0))
      (fun u => conj (Hl ((s : ℂ) / u)) * K u + (conj c * K u + conj k * K u)) u) bdryIn_Esq,
    rectBdry_const_mul, rectBdry_pw_add (A := fun u => conj (Hu ((s : ℂ) / u)) * K u)
      (B := fun u => conj c * K u + 0) (C := fun u => conj (Hl ((s : ℂ) / u)) * K u)
      (D := fun u => conj c * K u + conj k * K u) (by norm_num) (by norm_num) cA
      ((continuousOn_const.mul (cK.mono inter_subset_left)).add continuousOn_const) cC
      ((continuousOn_const.mul (cK.mono inter_subset_left)).add
        (continuousOn_const.mul (cK.mono inter_subset_left))) bdryLo_Esq bdryUp_Esq,
    rectBdry_pw_add (A := fun u => conj c * K u) (B := fun _ => 0) (C := fun u => conj c * K u)
      (D := fun u => conj k * K u) (by norm_num) (by norm_num)
      (continuousOn_const.mul (cK.mono inter_subset_left)) continuousOn_const
      (continuousOn_const.mul (cK.mono inter_subset_left))
      (continuousOn_const.mul (cK.mono inter_subset_left)) bdryLo_Esq bdryUp_Esq]
  · have e : pw 0 (fun u => conj c * K u) (fun u => conj c * K u) = fun u => conj c * K u := by
      funext z; unfold pw; split_ifs <;> rfl
    rw [e, rectBdry_const_mul, rectBdry_sqZ_circle hdK, hKdef,
      circleIntegral_inversion η.h hτ0 (by norm_num : (0 : ℝ) < 1 / 2),
      show ‖(s : ℂ)‖ / (1 / 2) = 2 * ‖(s : ℂ)‖ by ring, ← circle_NA_invariance hτ0 hτ η.hh]
    simp only [PlanarForm.A2]
    push_cast
    ring_nf
  · intro u hE
    have h1 : 1 / 4 < ‖u‖ := by linarith [(Esq_edgeZ hE).1]
    have h2 : ‖u‖ < 1 := by linarith [(Esq_edgeZ hE).2]
    have huW : 16 * (Pt2 + ((1 / 16 : ℝ) : ℂ) * u - Pt2) = u := by push_cast; ring
    have hcomp := η.comp₂ u h1 h2
    have hf : η.f (Pt2 + ((1 / 16 : ℝ) : ℂ) * u) = 16 * K u := by
      push_cast; rw [hKdef]; simp only; rw [hcomp]; ring
    have him : (Pt2 + ((1 / 16 : ℝ) : ℂ) * u).im ≤ 3 / 4 ↔ u.im ≤ 0 := by
      rw [affine_im]; simp only [Pt2_im]; constructor <;> intro h <;> linarith
    unfold pw
    by_cases h : u.im ≤ 0
    · rw [if_pos (him.mpr h), if_pos h]; beta_reduce
      rw [hl _ (Esq_V2L hE h), huW, hf, map_add]; ring
    · have h' : 0 ≤ u.im := le_of_lt (not_le.mp h)
      rw [if_neg (fun h'' => h (him.mp h'')), if_neg h]; beta_reduce
      rw [hu _ (Esq_V2U hE h'), huW, hf, map_add, map_add]; ring

end Match

/-! ### The outer boundary for a primitive on a neighbourhood of the edges -/

section OuterGen

variable {τ : ℂ} (ω η : PlanarForm τ) {F : ℂ → ℂ} {U : Set ℂ} (hUD : U ⊆ Dom)
  (hF : ∀ W ∈ U, HasDerivAt F (ω.f W) W)
  (hl : ∀ y ∈ Icc (1 / 4 : ℝ) (5 / 4), ((1 / 4 : ℝ) : ℂ) + y * I ∈ U)
  (hr : ∀ y ∈ Icc (1 / 4 : ℝ) (5 / 4), ((5 / 4 : ℝ) : ℂ) + y * I ∈ U)
  (hb : ∀ x ∈ Icc (1 / 4 : ℝ) (5 / 4), (x : ℂ) + ((1 / 4 : ℝ) : ℂ) * I ∈ U)
  (ht : ∀ x ∈ Icc (1 / 4 : ℝ) (5 / 4), (x : ℂ) + ((5 / 4 : ℝ) : ℂ) * I ∈ U)

include hUD hF hl hr hb in
theorem jump_re_gen {y : ℝ} (hy : y ∈ Icc (1 / 4 : ℝ) (5 / 4)) :
    F (((5 / 4 : ℝ) : ℂ) + y * I) = F (((1 / 4 : ℝ) : ℂ) + y * I) + ω.A1 := by
  have cf : ContinuousOn ω.f U := ω.hf.continuousOn.mono hUD
  have hR := vert_ftc (G := F) (Φ := ω.f) (a := 1 / 4) (b := y) (x := 5 / 4)
    (fun t ht => hF _ (hr _ (uIcc_sub hy ht))) (continuousOn_vert cf fun t ht => hr _ (uIcc_sub hy ht))
  have hL := vert_ftc (G := F) (Φ := ω.f) (a := 1 / 4) (b := y) (x := 1 / 4)
    (fun t ht => hF _ (hl _ (uIcc_sub hy ht))) (continuousOn_vert cf fun t ht => hl _ (uIcc_sub hy ht))
  have hB := horiz_ftc (G := F) (Φ := ω.f) (a := 1 / 4) (b := 5 / 4) (y := 1 / 4)
    (fun t ht => hF _ (hb _ (uIcc_full ▸ ht))) (continuousOn_horiz cf fun t ht => hb _ (uIcc_full ▸ ht))
  have heq : (∫ t : ℝ in (1 / 4 : ℝ)..y, ω.f (((5 / 4 : ℝ) : ℂ) + t * I)) =
      ∫ t : ℝ in (1 / 4 : ℝ)..y, ω.f (((1 / 4 : ℝ) : ℂ) + t * I) :=
    integral_congr fun t ht => ω.per_re t (uIcc_sub hy ht)
  rw [heq] at hR
  unfold PlanarForm.A1
  rw [hB]
  linear_combination hL - hR

include hUD hF hl hb ht in
theorem jump_im_gen {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) (5 / 4)) :
    F (x + ((5 / 4 : ℝ) : ℂ) * I) = F (x + ((1 / 4 : ℝ) : ℂ) * I) + ω.B1 := by
  have cf : ContinuousOn ω.f U := ω.hf.continuousOn.mono hUD
  have hT := horiz_ftc (G := F) (Φ := ω.f) (a := 1 / 4) (b := x) (y := 5 / 4)
    (fun t h => hF _ (ht _ (uIcc_sub hx h))) (continuousOn_horiz cf fun t h => ht _ (uIcc_sub hx h))
  have hB := horiz_ftc (G := F) (Φ := ω.f) (a := 1 / 4) (b := x) (y := 1 / 4)
    (fun t h => hF _ (hb _ (uIcc_sub hx h))) (continuousOn_horiz cf fun t h => hb _ (uIcc_sub hx h))
  have hL := vert_ftc (G := F) (Φ := ω.f) (a := 1 / 4) (b := 5 / 4) (x := 1 / 4)
    (fun t h => hF _ (hl _ (uIcc_full ▸ h))) (continuousOn_vert cf fun t h => hl _ (uIcc_full ▸ h))
  have heq : (∫ t : ℝ in (1 / 4 : ℝ)..x, ω.f (t + ((5 / 4 : ℝ) : ℂ) * I)) =
      ∫ t : ℝ in (1 / 4 : ℝ)..x, ω.f (t + ((1 / 4 : ℝ) : ℂ) * I) :=
    integral_congr fun t h => ω.per_im t (uIcc_sub hx h)
  rw [heq] at hT
  unfold PlanarForm.B1
  rw [hL]
  linear_combination hB - hT

include hUD hF hl hr hb ht in
/-- **The outer boundary integral of `conj F · η`** for a primitive on any neighbourhood of
the edges. -/
theorem rectBdry_outer_gen :
    rectBdry (fun W => conj (F W) * η.f W) (1 / 4) (5 / 4) (1 / 4) (5 / 4) =
      conj ω.A1 * η.B1 - conj ω.B1 * η.A1 := by
  have hFc : ContinuousOn (fun W => conj (F W)) U := fun W hW =>
    (continuous_conj.continuousAt.comp (hF W hW).continuousAt).continuousWithinAt
  have hgc : ContinuousOn η.f U := η.hf.continuousOn.mono hUD
  have hFg : ContinuousOn (fun W => conj (F W) * η.f W) U := hFc.mul hgc
  have iFb : IntervalIntegrable (fun x : ℝ => conj (F (x + ((1 / 4 : ℝ) : ℂ) * I)) *
      η.f (x + ((1 / 4 : ℝ) : ℂ) * I)) MeasureTheory.volume (1 / 4) (5 / 4) :=
    (continuousOn_horiz hFg fun x hx => hb _ (uIcc_full ▸ hx)).intervalIntegrable
  have igb : IntervalIntegrable (fun x : ℝ => η.f (x + ((1 / 4 : ℝ) : ℂ) * I))
      MeasureTheory.volume (1 / 4) (5 / 4) :=
    (continuousOn_horiz hgc fun x hx => hb _ (uIcc_full ▸ hx)).intervalIntegrable
  have iFl : IntervalIntegrable (fun y : ℝ => conj (F (((1 / 4 : ℝ) : ℂ) + y * I)) *
      η.f (((1 / 4 : ℝ) : ℂ) + y * I)) MeasureTheory.volume (1 / 4) (5 / 4) :=
    (continuousOn_vert hFg fun y hy => hl _ (uIcc_full ▸ hy)).intervalIntegrable
  have igl : IntervalIntegrable (fun y : ℝ => η.f (((1 / 4 : ℝ) : ℂ) + y * I))
      MeasureTheory.volume (1 / 4) (5 / 4) :=
    (continuousOn_vert hgc fun y hy => hl _ (uIcc_full ▸ hy)).intervalIntegrable
  have hT : (∫ x : ℝ in (1 / 4 : ℝ)..(5 / 4), conj (F (x + ((5 / 4 : ℝ) : ℂ) * I)) *
      η.f (x + ((5 / 4 : ℝ) : ℂ) * I)) =
      (∫ x : ℝ in (1 / 4 : ℝ)..(5 / 4), conj (F (x + ((1 / 4 : ℝ) : ℂ) * I)) *
        η.f (x + ((1 / 4 : ℝ) : ℂ) * I)) + conj ω.B1 * η.A1 := by
    rw [PlanarForm.A1, ← intervalIntegral.integral_const_mul, ← integral_add iFb (igb.const_mul _)]
    refine integral_congr fun x hx => ?_
    have hx' := uIcc_full ▸ hx
    rw [jump_im_gen ω hUD hF hl hb ht hx', η.per_im x hx', map_add]
    ring
  have hR : (∫ y : ℝ in (1 / 4 : ℝ)..(5 / 4), conj (F (((5 / 4 : ℝ) : ℂ) + y * I)) *
      η.f (((5 / 4 : ℝ) : ℂ) + y * I)) =
      (∫ y : ℝ in (1 / 4 : ℝ)..(5 / 4), conj (F (((1 / 4 : ℝ) : ℂ) + y * I)) *
        η.f (((1 / 4 : ℝ) : ℂ) + y * I)) +
        conj ω.A1 * ∫ y : ℝ in (1 / 4 : ℝ)..(5 / 4), η.f (((1 / 4 : ℝ) : ℂ) + y * I) := by
    rw [← intervalIntegral.integral_const_mul, ← integral_add iFl (igl.const_mul _)]
    refine integral_congr fun y hy => ?_
    have hy' := uIcc_full ▸ hy
    rw [jump_re_gen ω hUD hF hl hr hb hy', η.per_re y hy', map_add]
    ring
  unfold rectBdry
  rw [hT, hR]
  simp only [PlanarForm.B1]
  ring

end OuterGen

/-! ### The crossing arc in the upper cut domain -/

theorem cut_mem_UU0 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    PlanarForm.cutW 0 + t * PlanarForm.cutD 0 ∈ UU := by
  obtain ⟨t0, t1⟩ := ht
  by_cases h : t < 3 / 10
  · refine Or.inr ?_; rw [mem_orect, cut_re0, cut_im0]
    exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩
  · refine Or.inl (Or.inl (Or.inl ?_)); rw [mem_orect, cut_re0, cut_im0]
    push_neg at h
    exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩

theorem cut_mem_UU1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    PlanarForm.cutW 1 + t * PlanarForm.cutD 1 ∈ UU := by
  obtain ⟨t0, t1⟩ := ht
  refine Or.inl (Or.inl (Or.inl ?_)); rw [mem_orect, cut_re1, cut_im1]
  exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩

theorem cut_mem_UU2 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    PlanarForm.cutW 2 + t * PlanarForm.cutD 2 ∈ UU := by
  obtain ⟨t0, t1⟩ := ht
  by_cases h : 7 / 10 < t
  · refine Or.inl (Or.inr ?_); rw [mem_orect, cut_re2, cut_im2]
    exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩
  · refine Or.inl (Or.inl (Or.inl ?_)); rw [mem_orect, cut_re2, cut_im2]
    push_neg at h
    exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩

theorem cut_mem_UU (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    PlanarForm.cutW k + t * PlanarForm.cutD k ∈ UU := by
  fin_cases k
  · exact cut_mem_UU0 ht
  · exact cut_mem_UU1 ht
  · exact cut_mem_UU2 ht

theorem crossing_ftc_UU {τ : ℂ} (ω : PlanarForm τ) {F : ℂ → ℂ}
    (hF : ∀ W ∈ UU, HasDerivAt F (ω.f W) W) :
    (∑ k, ∫ t in (0 : ℝ)..1, PlanarForm.cutD k * ω.f (PlanarForm.cutW k + t * PlanarForm.cutD k)) =
      F (Pt1 + 1 / 32) - F (Pt2 + 1 / 32) := by
  have hk : ∀ k : Fin 3, (∫ t in (0 : ℝ)..1, PlanarForm.cutD k *
      ω.f (PlanarForm.cutW k + t * PlanarForm.cutD k)) =
      F (PlanarForm.cutW k + PlanarForm.cutD k) - F (PlanarForm.cutW k) := by
    intro k
    apply seg_ftc
    · intro t ht; exact hF _ (cut_mem_UU k ht)
    · exact ω.hf.continuousOn.comp (by fun_prop) fun t ht => UU_Dom (cut_mem_UU k ht)
  rw [Fin.sum_univ_three, hk, hk, hk, cut_join0, cut_join1, cut_end, cut_start]
  ring

end ArithCoh.Jorgenson.Degeneration.PairZero.Stokes
