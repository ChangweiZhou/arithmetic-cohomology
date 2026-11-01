module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1StokesPlanar

/-!
# The cut cover of the torus exterior and the global primitive

The flat genus-1 base of member 1 of the (2,1) pair is `ℂ/(ℤ + iℤ)` with the fundamental
rectangle `[1/4,5/4]²`; the plumbing removes the disks `|W - pₖ| ≤ 1/64` around
`p₁ = 1/2 + 3i/4`, `p₂ = 1 + 3i/4` (radius `ε/4`, `ε = 1/16`). The neck charts are
`z = (W - p₁)/ε` and `z = τ / ((W - p₂)/ε)` on the overlap annuli `Aₖ : 1/64 < |W - pₖ| < 1/16`.

This file covers the fundamental rectangle minus the two open squares
`Q₁ = [122,134]/256 × [186,198]/256`, `Q₂ = [250,262]/256 × [186,198]/256` by seven open
pieces (two horizontal slabs, three middle rectangles and the two overlap annuli) and glues
primitives along them (`exists_global_primitive`): **a function holomorphic on the exterior
region with primitives on the two overlap annuli has a global primitive on the cut cover, equal
to the given annulus primitives up to constants.** No period condition is needed beyond the
annulus primitives themselves.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex Metric

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero.Stokes

/-! ### The geometry -/

/-- The first marked point `1/2 + 3i/4`. -/
def Pt1 : ℂ := ⟨1 / 2, 3 / 4⟩
/-- The second marked point `1 + 3i/4`. -/
def Pt2 : ℂ := ⟨1, 3 / 4⟩

/-- The open rectangle `(a,b) × (c,d)`. -/
abbrev orect (a b c d : ℝ) : Set ℂ := Ioo a b ×ℂ Ioo c d

theorem mem_orect {a b c d : ℝ} {W : ℂ} : W ∈ orect a b c d ↔ a < W.re ∧ W.re < b ∧ c < W.im ∧ W.im < d := by
  simp [orect, mem_reProdIm, and_assoc]

theorem isOpen_orect (a b c d : ℝ) : IsOpen (orect a b c d) := isOpen_Ioo.reProdIm isOpen_Ioo

theorem convex_reProdIm {s t : Set ℝ} (hs : Convex ℝ s) (ht : Convex ℝ t) : Convex ℝ (s ×ℂ t) :=
  (hs.prod ht).linear_preimage Complex.equivRealProdLm.toLinearMap

theorem convex_orect (a b c d : ℝ) : Convex ℝ (orect a b c d) :=
  convex_reProdIm (convex_Ioo a b) (convex_Ioo c d)

/-- The region where the exterior coefficient is holomorphic. -/
def Dom : Set ℂ := {W | W ∈ orect (1 / 8) (11 / 8) (1 / 8) (11 / 8) ∧ 1 / 64 < ‖W - Pt1‖ ∧
  1 / 64 < ‖W - Pt2‖}

theorem isOpen_Dom : IsOpen Dom :=
  (isOpen_orect _ _ _ _).inter
    ((isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)).inter
    (isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)))

/-- Bottom slab. -/
abbrev Sb : Set ℂ := orect (1 / 8) (11 / 8) (1 / 8) (187 / 256)
/-- Top slab. -/
abbrev St : Set ℂ := orect (1 / 8) (11 / 8) (197 / 256) (11 / 8)
/-- Left middle rectangle. -/
abbrev M1 : Set ℂ := orect (1 / 8) (123 / 256) (185 / 256) (199 / 256)
/-- Central middle rectangle. -/
abbrev M3 : Set ℂ := orect (133 / 256) (251 / 256) (185 / 256) (199 / 256)
/-- Right middle rectangle. -/
abbrev M5 : Set ℂ := orect (261 / 256) (11 / 8) (185 / 256) (199 / 256)
/-- First overlap annulus. -/
abbrev An1 : Set ℂ := annulus Pt1 (1 / 64) (1 / 16)
/-- Second overlap annulus. -/
abbrev An2 : Set ℂ := annulus Pt2 (1 / 64) (1 / 16)

/-- The cut cover. -/
def Ucov : Set ℂ := Sb ∪ M1 ∪ An1 ∪ M3 ∪ An2 ∪ M5 ∪ St

theorem re_le_norm_sub (W p : ℂ) : |W.re - p.re| ≤ ‖W - p‖ := by
  have := Complex.abs_re_le_norm (W - p); simpa using this

theorem im_le_norm_sub (W p : ℂ) : |W.im - p.im| ≤ ‖W - p‖ := by
  have := Complex.abs_im_le_norm (W - p); simpa using this

theorem norm_sub_le_re_im (W p : ℂ) : ‖W - p‖ ≤ |W.re - p.re| + |W.im - p.im| := by
  have := Complex.norm_le_abs_re_add_abs_im (W - p); simpa using this

@[simp] theorem Pt1_re : Pt1.re = 1 / 2 := rfl
@[simp] theorem Pt1_im : Pt1.im = 3 / 4 := rfl
@[simp] theorem Pt2_re : Pt2.re = 1 := rfl
@[simp] theorem Pt2_im : Pt2.im = 3 / 4 := rfl

/-- Membership in a ball from coordinate bounds. -/
theorem mem_ball_of {W p : ℂ} {r : ℝ} (h : |W.re - p.re| + |W.im - p.im| < r) : W ∈ ball p r := by
  rw [mem_ball, dist_eq_norm]; exact (norm_sub_le_re_im W p).trans_lt h

/-- On a set far from the inner circle, the annulus is the ball. -/
theorem annulus_inter_eq {p : ℂ} {a b : ℝ} {N : Set ℂ} (hN : ∀ W ∈ N, a < ‖W - p‖) :
    N ∩ annulus p a b = N ∩ ball p b := by
  ext W
  simp only [mem_inter_iff, annulus, mem_setOf_eq, mem_ball, dist_eq_norm]
  constructor
  · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, hN W h1, h2⟩

theorem disjoint_orect_re {a b c d a' b' c' d' : ℝ} (h : b ≤ a') :
    Disjoint (orect a b c d) (orect a' b' c' d') := by
  rw [Set.disjoint_left]; intro W h1 h2; rw [mem_orect] at h1 h2; linarith [h1.2.1, h2.1]

theorem disjoint_orect_re' {a b c d a' b' c' d' : ℝ} (h : b' ≤ a) :
    Disjoint (orect a b c d) (orect a' b' c' d') := (disjoint_orect_re h).symm

theorem disjoint_orect_im {a b c d a' b' c' d' : ℝ} (h : d ≤ c') :
    Disjoint (orect a b c d) (orect a' b' c' d') := by
  rw [Set.disjoint_left]; intro W h1 h2; rw [mem_orect] at h1 h2; linarith [h1.2.2.2, h2.2.2.1]

theorem annulus_subset_ball (p : ℂ) (a b : ℝ) : annulus p a b ⊆ ball p b := by
  intro W hW; rw [mem_ball, dist_eq_norm]; exact hW.2

theorem disjoint_annulus_orect_re {p : ℂ} {a b a' b' c' d' : ℝ}
    (h : b' ≤ p.re - b ∨ p.re + b ≤ a') : Disjoint (annulus p a b) (orect a' b' c' d') := by
  rw [Set.disjoint_left]
  intro W h1 h2
  rw [mem_orect] at h2
  have h3 := (re_le_norm_sub W p).trans_lt h1.2
  rw [abs_lt] at h3
  rcases h with h | h <;> linarith [h2.1, h2.2.1, h3.1, h3.2]

theorem disjoint_annulus_orect_im {p : ℂ} {a b a' b' c' d' : ℝ}
    (h : d' ≤ p.im - b ∨ p.im + b ≤ c') : Disjoint (annulus p a b) (orect a' b' c' d') := by
  rw [Set.disjoint_left]
  intro W h1 h2
  rw [mem_orect] at h2
  have h3 := (im_le_norm_sub W p).trans_lt h1.2
  rw [abs_lt] at h3
  rcases h with h | h <;> linarith [h2.2.2.1, h2.2.2.2, h3.1, h3.2]

theorem far_re {p : ℂ} {a a' b' c' d' : ℝ} (ha : 0 ≤ a) (h : b' ≤ p.re - a ∨ p.re + a ≤ a') :
    ∀ W ∈ orect a' b' c' d', a < ‖W - p‖ := by
  intro W hW
  rw [mem_orect] at hW
  refine lt_of_lt_of_le ?_ (re_le_norm_sub W p)
  rcases h with h | h
  · rw [abs_sub_comm, abs_of_pos (by linarith [hW.2.1])]; linarith [hW.2.1]
  · rw [abs_of_pos (by linarith [hW.1])]; linarith [hW.1]

theorem far_im {p : ℂ} {a a' b' c' d' : ℝ} (ha : 0 ≤ a) (h : d' ≤ p.im - a ∨ p.im + a ≤ c') :
    ∀ W ∈ orect a' b' c' d', a < ‖W - p‖ := by
  intro W hW
  rw [mem_orect] at hW
  refine lt_of_lt_of_le ?_ (im_le_norm_sub W p)
  rcases h with h | h
  · rw [abs_sub_comm, abs_of_pos (by linarith [hW.2.2.2])]; linarith [hW.2.2.2]
  · rw [abs_of_pos (by linarith [hW.2.2.1])]; linarith [hW.2.2.1]

theorem convex_ball_inter_orect (p : ℂ) (r a b c d : ℝ) : Convex ℝ (orect a b c d ∩ ball p r) :=
  (convex_orect a b c d).inter (convex_ball p r)

theorem convex_orect_inter (a b c d a' b' c' d' : ℝ) :
    Convex ℝ (orect a b c d ∩ orect a' b' c' d') :=
  (convex_orect a b c d).inter (convex_orect a' b' c' d')

/-! ### The pieces lie in the holomorphy region -/

theorem orect_subset_Dom {a b c d : ℝ} (h1 : 1 / 8 ≤ a) (h2 : b ≤ 11 / 8) (h3 : 1 / 8 ≤ c)
    (h4 : d ≤ 11 / 8) (hf1 : ∀ W ∈ orect a b c d, 1 / 64 < ‖W - Pt1‖)
    (hf2 : ∀ W ∈ orect a b c d, 1 / 64 < ‖W - Pt2‖) : orect a b c d ⊆ Dom := by
  intro W hW
  refine ⟨?_, hf1 W hW, hf2 W hW⟩
  rw [mem_orect] at hW ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem An1_subset_Dom : An1 ⊆ Dom := by
  intro W hW
  have hre := (re_le_norm_sub W Pt1).trans_lt hW.2
  have him := (im_le_norm_sub W Pt1).trans_lt hW.2
  rw [abs_lt] at hre him
  simp only [Pt1_re, Pt1_im] at hre him
  refine ⟨?_, hW.1, ?_⟩
  · rw [mem_orect]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine lt_of_lt_of_le ?_ (re_le_norm_sub W Pt2)
    rw [abs_sub_comm, abs_of_pos (by simp; linarith)]; simp; linarith

theorem An2_subset_Dom : An2 ⊆ Dom := by
  intro W hW
  have hre := (re_le_norm_sub W Pt2).trans_lt hW.2
  have him := (im_le_norm_sub W Pt2).trans_lt hW.2
  rw [abs_lt] at hre him
  simp only [Pt2_re, Pt2_im] at hre him
  refine ⟨?_, ?_, hW.1⟩
  · rw [mem_orect]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine lt_of_lt_of_le ?_ (re_le_norm_sub W Pt1)
    rw [abs_of_pos (by simp; linarith)]; simp; linarith

theorem Sb_subset_Dom : Sb ⊆ Dom :=
  orect_subset_Dom (by norm_num) le_rfl le_rfl (by norm_num)
    (far_im (by norm_num) (Or.inl (by simp; norm_num))) (far_im (by norm_num) (Or.inl (by simp; norm_num)))
theorem St_subset_Dom : St ⊆ Dom :=
  orect_subset_Dom (by norm_num) le_rfl (by norm_num) le_rfl
    (far_im (by norm_num) (Or.inr (by simp; norm_num))) (far_im (by norm_num) (Or.inr (by simp; norm_num)))
theorem M1_subset_Dom : M1 ⊆ Dom :=
  orect_subset_Dom le_rfl (by norm_num) (by norm_num) (by norm_num)
    (far_re (by norm_num) (Or.inl (by simp; norm_num))) (far_re (by norm_num) (Or.inl (by simp; norm_num)))
theorem M3_subset_Dom : M3 ⊆ Dom :=
  orect_subset_Dom (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (far_re (by norm_num) (Or.inr (by simp; norm_num))) (far_re (by norm_num) (Or.inl (by simp; norm_num)))
theorem M5_subset_Dom : M5 ⊆ Dom :=
  orect_subset_Dom (by norm_num) le_rfl (by norm_num) (by norm_num)
    (far_re (by norm_num) (Or.inr (by simp; norm_num))) (far_re (by norm_num) (Or.inr (by simp; norm_num)))

theorem Ucov_subset_Dom : Ucov ⊆ Dom := by
  intro W hW
  simp only [Ucov, mem_union] at hW
  rcases hW with (((((h | h) | h) | h) | h) | h) | h
  · exact Sb_subset_Dom h
  · exact M1_subset_Dom h
  · exact An1_subset_Dom h
  · exact M3_subset_Dom h
  · exact An2_subset_Dom h
  · exact M5_subset_Dom h
  · exact St_subset_Dom h

theorem isOpen_Ucov : IsOpen Ucov := by
  unfold Ucov
  exact (((((((isOpen_orect _ _ _ _).union (isOpen_orect _ _ _ _)).union
    (isOpen_annulus _ _ _)).union (isOpen_orect _ _ _ _)).union (isOpen_annulus _ _ _)).union
    (isOpen_orect _ _ _ _)).union (isOpen_orect _ _ _ _))

/-- A primitive on an open convex piece of the holomorphy region. -/
theorem orect_primitive {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Dom) {a b c d : ℝ}
    (hs : orect a b c d ⊆ Dom) : ∃ P : ℂ → ℂ, ∀ W ∈ orect a b c d, HasDerivAt P (f W) W := by
  obtain ⟨P, hP⟩ := (convex_orect a b c d).exists_forall_hasDerivWithinAt (𝕜 := ℂ) (hf.mono hs)
  exact ⟨P, fun W hW => (hP W hW).hasDerivAt ((isOpen_orect a b c d).mem_nhds hW)⟩

/-! ### Preconnected overlaps -/

theorem mk_mem_orect {a b c d x y : ℝ} (h1 : a < x) (h2 : x < b) (h3 : c < y) (h4 : y < d) :
    (⟨x, y⟩ : ℂ) ∈ orect a b c d := by
  rw [mem_orect]; exact ⟨h1, h2, h3, h4⟩

theorem mk_mem_ball {p : ℂ} {x y r : ℝ} (h : |x - p.re| + |y - p.im| < r) :
    (⟨x, y⟩ : ℂ) ∈ ball p r := mem_ball_of h

/-- The overlaps along the gluing order are preconnected and nonempty. -/
theorem overlap2 : IsPreconnected (Sb ∩ M1) ∧ (Sb ∩ M1).Nonempty :=
  ⟨(convex_orect_inter _ _ _ _ _ _ _ _).isPreconnected,
    ⟨⟨1 / 4, 186 / 256⟩, mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩⟩

theorem overlap3 : IsPreconnected ((Sb ∪ M1) ∩ An1) ∧ ((Sb ∪ M1) ∩ An1).Nonempty := by
  have e1 : Sb ∩ An1 = Sb ∩ ball Pt1 (1 / 16) :=
    annulus_inter_eq (far_im (by norm_num) (Or.inl (by simp; norm_num)))
  have e2 : M1 ∩ An1 = M1 ∩ ball Pt1 (1 / 16) :=
    annulus_inter_eq (far_re (by norm_num) (Or.inl (by simp; norm_num)))
  rw [union_inter_distrib_right, e1, e2]
  have hx : (⟨122 / 256, 186 / 256⟩ : ℂ) ∈ Sb ∩ ball Pt1 (1 / 16) ∩ (M1 ∩ ball Pt1 (1 / 16)) := by
    have hb : (⟨122 / 256, 186 / 256⟩ : ℂ) ∈ ball Pt1 (1 / 16) := by
      apply mk_mem_ball; simp only [Pt1_re, Pt1_im]; norm_num [abs_of_neg]
    exact ⟨⟨mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num), hb⟩,
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num), hb⟩
  exact ⟨IsPreconnected.union _ hx.1 hx.2 (convex_ball_inter_orect _ _ _ _ _ _).isPreconnected
    (convex_ball_inter_orect _ _ _ _ _ _).isPreconnected, ⟨_, Or.inl hx.1⟩⟩

theorem pt_ball1 {x y : ℝ} (h : |x - 1 / 2| + |y - 3 / 4| < 1 / 16) :
    (⟨x, y⟩ : ℂ) ∈ ball Pt1 (1 / 16) := mk_mem_ball (by simpa using h)

theorem pt_ball2 {x y : ℝ} (h : |x - 1| + |y - 3 / 4| < 1 / 16) :
    (⟨x, y⟩ : ℂ) ∈ ball Pt2 (1 / 16) := mk_mem_ball (by simpa using h)

theorem An1_inter_An2 : An1 ∩ An2 = ∅ := by
  rw [← Set.disjoint_iff_inter_eq_empty, Set.disjoint_left]
  intro W h1 h2
  have a := (re_le_norm_sub W Pt1).trans_lt h1.2
  have b := (re_le_norm_sub W Pt2).trans_lt h2.2
  rw [abs_lt] at a b
  simp only [Pt1_re, Pt2_re] at a b
  linarith [a.2, b.1]

theorem overlap4 : IsPreconnected ((Sb ∪ M1 ∪ An1) ∩ M3) ∧ ((Sb ∪ M1 ∪ An1) ∩ M3).Nonempty := by
  have e0 : M1 ∩ M3 = ∅ := Set.disjoint_iff_inter_eq_empty.mp (disjoint_orect_re (by norm_num))
  have e1 : An1 ∩ M3 = M3 ∩ ball Pt1 (1 / 16) := by
    rw [inter_comm]; exact annulus_inter_eq (far_re (by norm_num) (Or.inr (by simp; norm_num)))
  simp only [union_inter_distrib_right, e0, e1, union_empty]
  have hx : (⟨134 / 256, 186 / 256⟩ : ℂ) ∈ (Sb ∩ M3) ∩ (M3 ∩ ball Pt1 (1 / 16)) :=
    ⟨⟨mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      pt_ball1 (by norm_num [abs_of_neg, abs_of_pos])⟩
  exact ⟨IsPreconnected.union _ hx.1 hx.2 (convex_orect_inter _ _ _ _ _ _ _ _).isPreconnected
    (convex_ball_inter_orect _ _ _ _ _ _).isPreconnected, ⟨_, Or.inl hx.1⟩⟩

theorem overlap5 : IsPreconnected ((Sb ∪ M1 ∪ An1 ∪ M3) ∩ An2) ∧
    ((Sb ∪ M1 ∪ An1 ∪ M3) ∩ An2).Nonempty := by
  have e0 : M1 ∩ An2 = ∅ := by
    rw [inter_comm]
    exact Set.disjoint_iff_inter_eq_empty.mp
      (disjoint_annulus_orect_re (Or.inl (by simp; norm_num)))
  have e1 : Sb ∩ An2 = Sb ∩ ball Pt2 (1 / 16) :=
    annulus_inter_eq (far_im (by norm_num) (Or.inl (by simp; norm_num)))
  have e2 : M3 ∩ An2 = M3 ∩ ball Pt2 (1 / 16) :=
    annulus_inter_eq (far_re (by norm_num) (Or.inl (by simp; norm_num)))
  simp only [union_inter_distrib_right, e0, e1, e2, An1_inter_An2, union_empty]
  have hx : (⟨250 / 256, 186 / 256⟩ : ℂ) ∈ (Sb ∩ ball Pt2 (1 / 16)) ∩ (M3 ∩ ball Pt2 (1 / 16)) :=
    ⟨⟨mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      pt_ball2 (by norm_num [abs_of_neg, abs_of_pos])⟩,
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      pt_ball2 (by norm_num [abs_of_neg, abs_of_pos])⟩
  exact ⟨IsPreconnected.union _ hx.1 hx.2 (convex_ball_inter_orect _ _ _ _ _ _).isPreconnected
    (convex_ball_inter_orect _ _ _ _ _ _).isPreconnected, ⟨_, Or.inl hx.1⟩⟩

theorem overlap6 : IsPreconnected ((Sb ∪ M1 ∪ An1 ∪ M3 ∪ An2) ∩ M5) ∧
    ((Sb ∪ M1 ∪ An1 ∪ M3 ∪ An2) ∩ M5).Nonempty := by
  have e0 : M1 ∩ M5 = ∅ := Set.disjoint_iff_inter_eq_empty.mp (disjoint_orect_re (by norm_num))
  have e0' : M3 ∩ M5 = ∅ := Set.disjoint_iff_inter_eq_empty.mp (disjoint_orect_re (by norm_num))
  have e1 : An1 ∩ M5 = ∅ :=
    Set.disjoint_iff_inter_eq_empty.mp (disjoint_annulus_orect_re (Or.inr (by simp; norm_num)))
  have e2 : An2 ∩ M5 = M5 ∩ ball Pt2 (1 / 16) := by
    rw [inter_comm]; exact annulus_inter_eq (far_re (by norm_num) (Or.inr (by simp; norm_num)))
  simp only [union_inter_distrib_right, e0, e0', e1, e2, union_empty]
  have hx : (⟨262 / 256, 186 / 256⟩ : ℂ) ∈ (Sb ∩ M5) ∩ (M5 ∩ ball Pt2 (1 / 16)) :=
    ⟨⟨mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      pt_ball2 (by norm_num [abs_of_neg, abs_of_pos])⟩
  exact ⟨IsPreconnected.union _ hx.1 hx.2 (convex_orect_inter _ _ _ _ _ _ _ _).isPreconnected
    (convex_ball_inter_orect _ _ _ _ _ _).isPreconnected, ⟨_, Or.inl hx.1⟩⟩

theorem overlap7 : IsPreconnected ((Sb ∪ M1 ∪ An1 ∪ M3 ∪ An2 ∪ M5) ∩ St) ∧
    ((Sb ∪ M1 ∪ An1 ∪ M3 ∪ An2 ∪ M5) ∩ St).Nonempty := by
  have e0 : Sb ∩ St = ∅ := Set.disjoint_iff_inter_eq_empty.mp (disjoint_orect_im (by norm_num))
  have e1 : An1 ∩ St = St ∩ ball Pt1 (1 / 16) := by
    rw [inter_comm]; exact annulus_inter_eq (far_im (by norm_num) (Or.inr (by simp; norm_num)))
  have e2 : An2 ∩ St = St ∩ ball Pt2 (1 / 16) := by
    rw [inter_comm]; exact annulus_inter_eq (far_im (by norm_num) (Or.inr (by simp; norm_num)))
  simp only [union_inter_distrib_right, e0, e1, e2, empty_union]
  have p1 : (⟨122 / 256, 198 / 256⟩ : ℂ) ∈ (M1 ∩ St) ∩ (St ∩ ball Pt1 (1 / 16)) :=
    ⟨⟨mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      pt_ball1 (by norm_num [abs_of_neg, abs_of_pos])⟩
  have p2 : (⟨134 / 256, 198 / 256⟩ : ℂ) ∈ (St ∩ ball Pt1 (1 / 16)) ∩ (M3 ∩ St) :=
    ⟨⟨mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      pt_ball1 (by norm_num [abs_of_neg, abs_of_pos])⟩,
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  have p3 : (⟨250 / 256, 198 / 256⟩ : ℂ) ∈ (M3 ∩ St) ∩ (St ∩ ball Pt2 (1 / 16)) :=
    ⟨⟨mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      pt_ball2 (by norm_num [abs_of_neg, abs_of_pos])⟩
  have p4 : (⟨262 / 256, 198 / 256⟩ : ℂ) ∈ (St ∩ ball Pt2 (1 / 16)) ∩ (M5 ∩ St) :=
    ⟨⟨mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      pt_ball2 (by norm_num [abs_of_neg, abs_of_pos])⟩,
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  have c1 := (convex_orect_inter (1 / 8) (123 / 256) (185 / 256) (199 / 256) (1 / 8) (11 / 8)
    (197 / 256) (11 / 8)).isPreconnected
  have c2 := (convex_ball_inter_orect Pt1 (1 / 16) (1 / 8) (11 / 8) (197 / 256) (11 / 8)).isPreconnected
  have c3 := (convex_orect_inter (133 / 256) (251 / 256) (185 / 256) (199 / 256) (1 / 8) (11 / 8)
    (197 / 256) (11 / 8)).isPreconnected
  have c4 := (convex_ball_inter_orect Pt2 (1 / 16) (1 / 8) (11 / 8) (197 / 256) (11 / 8)).isPreconnected
  have c5 := (convex_orect_inter (261 / 256) (11 / 8) (185 / 256) (199 / 256) (1 / 8) (11 / 8)
    (197 / 256) (11 / 8)).isPreconnected
  have u12 := IsPreconnected.union _ p1.1 p1.2 c1 c2
  have u123 := IsPreconnected.union _ (mem_union_right _ p2.1) p2.2 u12 c3
  have u1234 := IsPreconnected.union _ (mem_union_right _ p3.1) p3.2 u123 c4
  have u12345 := IsPreconnected.union _ (mem_union_right _ p4.1) p4.2 u1234 c5
  exact ⟨u12345, ⟨_, Or.inl (Or.inl (Or.inl (Or.inl p1.1)))⟩⟩

/-! ### The global primitive -/

/-- **The global primitive on the cut cover.** A function holomorphic on the exterior region,
with primitives `H₁`, `H₂` on the two overlap annuli, has a primitive on the cut cover which is
`H₁ + c₁` on the first and `H₂ + c₂` on the second annulus. -/
theorem exists_global_primitive {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Dom) {H₁ H₂ : ℂ → ℂ}
    (hH₁ : ∀ W ∈ An1, HasDerivAt H₁ (f W) W) (hH₂ : ∀ W ∈ An2, HasDerivAt H₂ (f W) W) :
    ∃ F : ℂ → ℂ, ∃ c₁ c₂ : ℂ, (∀ W ∈ Ucov, HasDerivAt F (f W) W) ∧
      (∀ W ∈ An1, F W = H₁ W + c₁) ∧ ∀ W ∈ An2, F W = H₂ W + c₂ := by
  obtain ⟨Pb, hPb⟩ := orect_primitive hf Sb_subset_Dom
  obtain ⟨Q1, hQ1⟩ := orect_primitive hf M1_subset_Dom
  obtain ⟨Q3, hQ3⟩ := orect_primitive hf M3_subset_Dom
  obtain ⟨Q5, hQ5⟩ := orect_primitive hf M5_subset_Dom
  obtain ⟨Pt, hPt⟩ := orect_primitive hf St_subset_Dom
  have o1 := isOpen_orect (1 / 8) (11 / 8) (1 / 8) (187 / 256)
  have o2 := o1.union (isOpen_orect (1 / 8) (123 / 256) (185 / 256) (199 / 256))
  have o3 := o2.union (isOpen_annulus Pt1 (1 / 64) (1 / 16))
  have o4 := o3.union (isOpen_orect (133 / 256) (251 / 256) (185 / 256) (199 / 256))
  have o5 := o4.union (isOpen_annulus Pt2 (1 / 64) (1 / 16))
  have o6 := o5.union (isOpen_orect (261 / 256) (11 / 8) (185 / 256) (199 / 256))
  obtain ⟨-, G2, hG2, -, -⟩ := primitive_glue o1 (isOpen_orect _ _ _ _) overlap2.1 overlap2.2
    hPb hQ1
  obtain ⟨c₁, G3, hG3, -, hG3a⟩ := primitive_glue o2 (isOpen_annulus _ _ _) overlap3.1
    overlap3.2 hG2 hH₁
  obtain ⟨-, G4, hG4, hG4o, -⟩ := primitive_glue o3 (isOpen_orect _ _ _ _) overlap4.1 overlap4.2
    hG3 hQ3
  obtain ⟨c₂, G5, hG5, hG5o, hG5a⟩ := primitive_glue o4 (isOpen_annulus _ _ _) overlap5.1
    overlap5.2 hG4 hH₂
  obtain ⟨-, G6, hG6, hG6o, -⟩ := primitive_glue o5 (isOpen_orect _ _ _ _) overlap6.1 overlap6.2
    hG5 hQ5
  obtain ⟨-, G7, hG7, hG7o, -⟩ := primitive_glue o6 (isOpen_orect _ _ _ _) overlap7.1 overlap7.2
    hG6 hPt
  refine ⟨G7, c₁, c₂, hG7, fun W hW => ?_, fun W hW => ?_⟩
  · rw [hG7o W (Or.inl (Or.inl (Or.inl (Or.inr hW)))), hG6o W (Or.inl (Or.inl (Or.inr hW))),
      hG5o W (Or.inl (Or.inr hW)), hG4o W (Or.inr hW), hG3a W hW]
  · rw [hG7o W (Or.inl (Or.inr hW)), hG6o W (Or.inr hW), hG5a W hW]

end ArithCoh.Jorgenson.Degeneration.PairZero.Stokes
